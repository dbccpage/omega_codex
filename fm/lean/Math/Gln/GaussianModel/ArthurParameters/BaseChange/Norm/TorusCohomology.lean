import Gln.GaussianModel.ArthurParameters.BaseChange.HasseNorm.Main
import Gln.GaussianModel.ArthurParameters.BaseChange.Norm.SplittingField
import Gln.GaussianModel.ArthurParameters.BaseChange.Norm.NormBijection

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change.Norms
open NumberField Chevalley Module
open GaussianFoundations.Ideles (diag inorm realIdele)
open scoped AdeleRing
variable {ι n F Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} (G : Chevalley C n) [Field F] [NumberField F] [Field Ω] [NumberField Ω]
  [Algebra F Ω] {d l M : ℕ} {θ : F →+* F}

section
variable {A : Type} [Group A] {σ : A →* A} {H : Subgroup A} (comm : ∀ a ∈ H, ∀ b ∈ H, Commute a b) (stable : ∀ a ∈ H, σ a ∈ H) (co : d.Coprime l)
include comm stable co

theorem exists_coboundary (key : ∀ t ∈ H, twistedNorm σ t l = 1 → ∃ s ∈ H, t ^ d * σ s = s) {a b} (ma : a ∈ H) (mb : b ∈ H) (e : twistedNorm σ a l = twistedNorm σ b l) :
    ∃ s ∈ H, s * a * (σ s)⁻¹ = b := by
  let : CommGroup H := { mul_comm a b := Subtype.ext (comm a a.2 b b.2) }
  let θ : H →* H := (σ.comp H.subtype).codRestrict _ fun a => stable a a.2
  have N (t : H) : (twistedNorm θ t l).1 = twistedNorm σ t.1 l := map_twistedNorm H.subtype (θ := θ) (θ' := σ) (fun _ => rfl) t l
  lift a to H using ma
  lift b to H using mb
  have one : twistedNorm θ (b / a) l = 1 := (map_div (normHom θ l) b a).trans (div_eq_one.2 (Subtype.ext (by simp [N, e])))
  obtain ⟨s, m, h⟩ := key _ (b / a).2 (by rw [← N, one]; rfl)
  obtain ⟨s, -, h : s / θ s = b / a⟩ := mem_of_coprime (H := .map (.id H / θ) ⊤) (x := b / a) co ⟨⟨s, m⟩, trivial, div_eq_iff_eq_mul.2 (Subtype.ext h.symm)⟩
    (by simpa only [one, div_one] using pow_div_twistedNorm θ (H := ⊤) (by simp) (x := b / a) trivial l)
  exact ⟨s, s.2, congrArg Subtype.val (show s * a * (θ s)⁻¹ = b by rw [mul_right_comm, ← div_eq_mul_inv, h, div_mul_cancel])⟩

theorem exists_powers {s t} (ms : s ∈ H) (mt : t ∈ H) (fix : σ t = t) (e : twistedNorm σ s l = t ^ d) : ∃ i j : ℤ, twistedNorm σ (s ^ i * t ^ j) l = t := by
  let : CommGroup H := { mul_comm a b := Subtype.ext (comm a a.2 b b.2) }
  obtain ⟨N, h⟩ : ∃ N : H →* A, ∀ t, N t = twistedNorm σ t.1 l :=
    ⟨H.subtype.comp (normHom ((σ.comp H.subtype).codRestrict H fun a => stable a a.2) l), fun t =>
      map_twistedNorm H.subtype (θ := (σ.comp H.subtype).codRestrict H _) (θ' := σ) (fun _ => rfl) t l⟩
  refine ⟨d.gcdA l, d.gcdB l, (h (⟨s, ms⟩ ^ d.gcdA l * ⟨t, mt⟩ ^ d.gcdB l)).symm.trans ?_⟩
  rw [map_mul, map_zpow, map_zpow, h, h, e, twistedNorm_fixed σ fix, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, ← Nat.gcd_eq_gcd_ab, co]; simp

end

theorem Good.hasse (h : Good θ l M) {x : Fˣ} (fix : θ x = x) {y : 𝔸[F]ˣ} (e : twistedNorm (adeleMap θ) y.1 l = algebraMap F _ x) : ∃ q : Fˣ, twistedNorm θ q.1 l = x := by
  obtain ⟨k, σ, d, ne, rfl⟩ := exists_fixedField (h.order ▸ h.prime)
  obtain rfl := d.trans h.order
  obtain ⟨a, ha⟩ := exists_of_fixed h.prime ne fix
  have := (generates h.prime ne).2.1
  obtain ⟨q, rfl⟩ := hasse_norm h.prime h.odd (x := a) y <| by
    rw [ha, ← e, prod_aut h.prime ne, twistedNorm_eq_prod]
    exact Finset.prod_congr rfl fun j _ => by rw [iterate_adeleMap]; congr 2; ext; simp
  refine ⟨.mk0 q fun e => x.ne_zero (by simp [← ha, e]), ?_⟩
  rw [Units.val_mk0, ← ha, Algebra.norm_eq_prod_automorphisms, prod_aut h.prime ne, twistedNorm_eq_prod]; simp

structure Frame (Ω : Type) [Field Ω] [NumberField Ω] [Algebra F Ω] (G : Chevalley C n) (l M : ℕ) (θ : F →+* F) (γ : G.points 𝔸[F]) (y : G.Space F) where
  Θ : Ω →+* Ω
  good : Good Θ l M
  comm : Θ.comp (algebraMap F Ω) = (algebraMap F Ω).comp θ
  galois : IsGalois F Ω
  central (τ : Gal(Ω/F)) : Commute Θ τ
  coprime : (finrank F Ω).Coprime l
  z : ι → Ωˣ
  sep : Separates G z z
  fix (i) : Θ (z i) = z i
  g : G.points 𝔸[F]
  base : ↑g⁻¹ = y
  k : G.points 𝔸[Ω]
  rational : extend G F Ω g * k ∈ G.rational Ω
  conj : k * toral G (fun i => diag (z i)) * k⁻¹ = extend G F Ω γ

variable {G} {γ : G.points 𝔸[F]} {y : G.Space F}

theorem smul_eq_self (t g : G.points 𝔸[F]) : t • (↑g⁻¹ : G.Space F) = ↑g⁻¹ ↔ g * t * g⁻¹ ∈ G.rational F := by
  rw [eq_comm, MulAction.Quotient.smul_coe, QuotientGroup.eq]; simp [mul_assoc]

theorem exists_frame (h : Good θ l M) (big : Large G l) (loop : γ • y = y) {w} (b : below θ w = w) (split : IsSplit G (localMap θ b) (G.component w γ)) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : NumberField Ω) (_ : Algebra F Ω), Nonempty (Frame Ω G l M θ γ y) := by
  obtain ⟨g, rfl⟩ : ∃ g : G.points 𝔸[F], ↑g⁻¹ = y := ⟨y.out⁻¹, by simp⟩
  obtain ⟨c, e⟩ := exists_mapPoints (AdeleRing.algebraMap_injective _ F) (G.mem_rational.1 ((smul_eq_self ..).1 loop))
  obtain ⟨z, sep, fix, k, s⟩ := split
  have s' := ((SemiconjBy.conj_mk g γ).map (G.component w)).mul_left s
  rw [← e, show G.component w (G.mapPoints (algebraMap F _) c) = G.mapPoints (algebraMap F _) c from ext_entries fun _ _ => GaussianFoundations.Ideles.ev_algebraMap ..] at s'
  obtain ⟨Ω, _, _, _, gal, Θ, dvd, comm, order, central, z, sep, fix, k, s⟩ := IsSplit.exists_field (γ := c) (localMap_algebraMap b) (h.isTame b).order ⟨z, sep, fix, _, s'⟩
  have m : G.mapPoints (algebraMap Ω _) k ∈ G.rational Ω := G.mem_rational.2 fun a b => ⟨k.1 a b, rfl⟩
  replace s := s.map (G.mapPoints (algebraMap Ω 𝔸[Ω]))
  rw [← show extend G F Ω (G.mapPoints (algebraMap F _) c) = G.mapPoints (algebraMap Ω _) (G.mapPoints (algebraMap F Ω) c) from
    ext_entries fun a b => adeleMap_algebraMap (algebraMap F Ω) (c.1 a b), e, map_toral] at s
  replace s := mul_inv_eq_of_eq_mul (((SemiconjBy.conj_mk g γ).map (extend G F Ω)).inv_symm_left.mul_left s).eq
  refine ⟨Ω, ‹_›, ‹_›, ‹_›, ⟨?_⟩⟩
  exact ⟨Θ, h.extend _ comm order, comm, gal, central, .coprime_dvd_left dvd (h.prime.coprime_factorial_of_lt big.card).symm, z, sep, fix, g, rfl,
    (extend G F Ω g)⁻¹ * G.mapPoints (algebraMap Ω 𝔸[Ω]) k, by rwa [mul_inv_cancel_left], s⟩

namespace Frame
variable (f : Frame Ω G l M θ γ y) {a : ι → 𝔸[Ω]ˣ} {s t x : G.points 𝔸[F]}

local notation "J" => extend G F Ω
local notation "ϑ" => G.mapPoints (adeleMap θ)

def ψ : (ι → 𝔸[Ω]ˣ) →* G.points 𝔸[Ω] := (MulAut.conj f.k).toMonoidHom.comp (toral G)
def turn : (ι → 𝔸[Ω]ˣ) →* ι → 𝔸[Ω]ˣ := (Units.map (adeleMap f.Θ : 𝔸[Ω] →* 𝔸[Ω])).compLeft ι

theorem ψ_apply (a) : f.ψ a = f.k * toral G a * f.k⁻¹ := rfl
theorem injective : Function.Injective f.ψ := (MulAut.conj f.k).injective.comp fun _ _ e => G.torus_injective congr($(e).1)
theorem commute_ψ (a b) : Commute (f.ψ a) (f.ψ b) := (Commute.all a b).map _

theorem exists_ψ {t} (h : Commute t (J γ)) : ∃ a, f.ψ a = t := by
  have s := f.conj ▸ SemiconjBy.conj_mk f.k (toral G fun i => diag (f.z i))
  exact ((f.sep.map (algebraMap Ω 𝔸[Ω])).exists_toral (s.inv_symm_left.mul_left (.mul_left h s))).imp fun a e => by simp [ψ_apply, e]

theorem mem_rational : J f.g * f.ψ a * (J f.g)⁻¹ ∈ G.rational Ω ↔ ∃ q : ι → Ωˣ, (fun i => diag (q i)) = a := by
  rw [show J f.g * f.ψ a * (J f.g)⁻¹ = J f.g * f.k * toral G a * (J f.g * f.k)⁻¹ by simp [ψ_apply, mul_assoc], mul_mem_cancel_right (inv_mem f.rational),
    mul_mem_cancel_left f.rational]
  refine ⟨fun m => ?_, fun ⟨q, e⟩ => Set.mem_of_eq_of_mem (e ▸ (map_toral G (algebraMap Ω 𝔸[Ω]) q).symm) (G.mem_rational.2 fun _ _ => ⟨_, rfl⟩)⟩
  have := (AdeleRing.algebraMap_injective (𝓞 Ω) Ω).nontrivial
  choose q e using fun i => char_single a i ▸ G.char_mem (diag (K := Ω)).range (fun b => by
    obtain ⟨x, e⟩ := G.mem_rational.1 m b b
    replace e : _ = (char (G.wt b) a).1 := e.trans (Matrix.diagonal_apply_eq _ b)
    exact ⟨.mk0 x fun z => Units.ne_zero _ (e.symm.trans (by simp [z])), Units.ext e⟩) (Pi.single i 1)
  exact ⟨q, funext e⟩

theorem smul_eq : t • y = y ↔ J (f.g * t * f.g⁻¹) ∈ G.rational Ω := by rw [extend_mem_rational, ← smul_eq_self, f.base]

theorem map_extend (t) : J (ϑ t) = G.mapPoints (adeleMap f.Θ) (J t) :=
  ext_entries fun _ _ => (adeleMap_comp ..).trans (.trans (by rw [f.comm]) (adeleMap_comp ..).symm)

theorem ψ_turn (fix : x * ϑ γ * x⁻¹ = γ) (a) : f.ψ (f.turn a) = J x * G.mapPoints (adeleMap f.Θ) (f.ψ a) * (J x)⁻¹ := by
  obtain ⟨c, h⟩ : ∃ c, ∀ a, J x * G.mapPoints (adeleMap f.Θ) (f.ψ a) * (J x)⁻¹ = c * f.ψ (f.turn a) * c⁻¹ :=
    ⟨J x * G.mapPoints (adeleMap f.Θ) f.k * f.k⁻¹, fun a => by simp [ψ_apply, mul_assoc, map_toral]; rfl⟩
  have := h fun i => diag (f.z i)
  rw [show f.turn (fun i => diag (f.z i)) = fun i => diag (f.z i) from funext fun i => Units.ext ((adeleMap_algebraMap ..).trans (congrArg _ (f.fix i))),
    ψ_apply, f.conj, ← map_extend, ← map_inv, ← map_mul, ← map_mul, fix] at this
  obtain ⟨b, rfl⟩ := f.exists_ψ (mul_inv_eq_iff_eq_mul.1 this.symm)
  rw [h, (f.commute_ψ ..).mul_inv_cancel]

theorem twistedNorm_turn (a i) : (twistedNorm f.turn a l i).1 = twistedNorm (adeleMap f.Θ) (a i).1 l :=
  map_twistedNorm ((Units.coeHom _).comp (Pi.evalMonoidHom (fun _ => 𝔸[Ω]ˣ) i)) (θ := f.turn) (fun _ => rfl) a l

theorem ψ_twistedNorm (fix : ϑ γ = γ) (e : f.ψ a = J t) : f.ψ (twistedNorm f.turn a l) = J (twistedNorm ϑ t l) := by
  rw [map_twistedNorm J f.map_extend, ← e]
  exact map_twistedNorm _ (by simpa using f.ψ_turn (x := 1) (by simpa)) ..

theorem exists_down : ∃ r : (ι → 𝔸[Ω]ˣ) →* G.points 𝔸[F], ∀ a, J (r a) = ((Finset.univ : Finset Gal(Ω/F)).toList.map fun τ => twist G τ (f.ψ a)).prod := by
  have := f.galois
  choose c h using fun (τ : Gal(Ω/F)) a => f.exists_ψ (twist_extend G τ γ ▸ Commute.map (f.conj ▸ f.commute_ψ a _ : Commute (f.ψ a) (J γ)) (twist G τ))
  let act (τ) : _ →* _ := .mk' (c τ) fun _ _ => f.injective (by simp only [map_mul, h])
  choose r e using fun a => descend G (E := F) (g := f.ψ ((∏ τ, act τ) a)) fun σ => by
    rw [← h, MonoidHom.finsetProd_apply]
    exact congrArg _ ((map_prod (act σ) ..).trans (Fintype.prod_equiv (.mulLeft σ) _ _ fun τ => f.injective (by simp [act, h, twist_twist])))
  refine ⟨.mk' r fun _ _ => (isClosedEmbedding_extend G (F := Ω)).injective (by simp only [map_mul, e]), fun a => (e a).trans ?_⟩
  rw [MonoidHom.finsetProd_apply, ← Finset.prod_map_toList, map_list_prod, List.map_map]
  exact congrArg _ (List.map_congr_left fun τ _ => h τ a)

@[irreducible] def down : (ι → 𝔸[Ω]ˣ) →* G.points 𝔸[F] := f.exists_down.choose

theorem extend_down (a) : J (f.down a) = ((Finset.univ : Finset Gal(Ω/F)).toList.map fun τ => twist G τ (f.ψ a)).prod := by
  unfold down; exact f.exists_down.choose_spec a

theorem conj_down (g a) : J (g * f.down a * g⁻¹) = ((Finset.univ : Finset Gal(Ω/F)).toList.map fun τ => twist G τ (J g * f.ψ a * (J g)⁻¹)).prod := by
  simp only [map_mul, map_inv, twist_extend, extend_down]
  exact (map_list_prod (MulAut.conj (J g)) _).trans (by rw [List.map_map]; rfl)

theorem down_mem {H : Subgroup (G.points 𝔸[Ω])} (h : ∀ τ : Gal(Ω/F), ∀ t ∈ H, twist G τ t ∈ H) {g} (m : J g * f.ψ a * (J g)⁻¹ ∈ H) : J (g * f.down a * g⁻¹) ∈ H :=
  f.conj_down g a ▸ list_prod_mem (List.forall_mem_map.2 fun τ _ => h τ _ m)

theorem down_eq (e : f.ψ a = J t) : f.down a = t ^ finrank F Ω := (isClosedEmbedding_extend G (F := Ω)).injective <| by
  have := f.galois
  simp [extend_down, e, ← IsGalois.card_aut_eq_finrank]

theorem commute_down (a) : Commute (f.down a) γ := .symm <| mul_inv_eq_iff_eq_mul.1 <| (isClosedEmbedding_extend G (F := Ω)).injective <| by
  rw [conj_down, ← f.conj, ← ψ_apply, (f.commute_ψ ..).mul_inv_cancel, extend_down]

theorem down_turn (fix : x * ϑ γ * x⁻¹ = γ) (a) : f.down (f.turn a) = x * ϑ (f.down a) * x⁻¹ := (isClosedEmbedding_extend G (F := Ω)).injective <| by
  have (τ : Gal(Ω/F)) (t) : twist G τ (G.mapPoints (adeleMap f.Θ) t) = G.mapPoints (adeleMap f.Θ) (twist G τ t) :=
    ext_entries fun _ _ => (adeleMap_comp ..).trans (.trans congr(adeleMap $((f.central τ).eq.symm) _) (adeleMap_comp ..).symm)
  simp only [map_mul, map_inv, f.map_extend, extend_down, f.ψ_turn fix, twist_extend, this, map_list_prod]
  exact .trans (by rw [List.map_map, List.map_map]; rfl) (map_list_prod (MulAut.conj (J x)) _).symm

theorem down_smul (q : ι → Ωˣ) : f.down (fun i => diag (q i)) • y = y := f.smul_eq.2 (f.down_mem (fun τ _ => (twist_mem_rational G τ).2) (f.mem_rational.2 ⟨q, rfl⟩))

theorem continuous_down : Continuous f.down := (isClosedEmbedding_extend G (F := Ω)).continuous_iff.2 <| .congr (continuous_list_prod _ fun τ _ =>
  (isHomeomorph_twist G τ).continuous.comp ((IsTopologicalGroup.continuous_conj f.k).comp (continuous_toral G))) fun a => (f.extend_down a).symm

include f

theorem commute (p : Commute s γ) (q : Commute t γ) : Commute s t := by
  obtain ⟨a, p⟩ := f.exists_ψ (p.map J)
  obtain ⟨b, q⟩ := f.exists_ψ (q.map J)
  exact .of_map (isClosedEmbedding_extend G (F := Ω)).injective (p ▸ q ▸ f.commute_ψ a b)

theorem mem_adjoin (c : Commute t γ) : t.1.1 ∈ Algebra.adjoin 𝔸[F] {γ.1.1} := by
  obtain ⟨a, e⟩ := f.exists_ψ (c.map J)
  have m : (f.ψ a).1.1 ∈ Algebra.adjoin 𝔸[Ω] {(J γ).1.1} := conj_mem_of_separates G (R := 𝔸[Ω]) (y := a)
    (fun _ _ ne => f.sep.map (algebraMap Ω 𝔸[Ω]) _ _ fun e => ne (by rw [e])) f.k (Algebra.subset_adjoin congr($(f.conj).1.1))
  rw [e, Algebra.adjoin_singleton_eq_range_aeval] at m
  obtain ⟨P, e : Polynomial.aeval _ P = _⟩ := m
  obtain ⟨r, p, q⟩ := exists_retraction (algebraMap F Ω)
  convert sum_mem fun j (_ : j ∈ Finset.range (P.natDegree + 1)) =>
    Subalgebra.smul_mem _ (pow_mem (Algebra.self_mem_adjoin_singleton 𝔸[F] γ.1.1) j) (addMap r (P.coeff j))
  simp only [Polynomial.aeval_eq_sum_range, show ∀ t, (J t).1.1 = (adeleMap (algebraMap F Ω)).mapMatrix t.1.1 from fun _ => rfl, ← map_pow] at e
  exact Matrix.ext fun a b => by simpa [-map_pow, Matrix.sum_apply, p, q] using congr(addMap r ($e a b)).symm

theorem exists_bounded (fix : ϑ γ = γ) (c : Commute t γ) : ∃ s, Commute s γ ∧ ϑ s = s ∧ ∃ Z, IsCompact Z ∧ ∀ k : ℤ, (t * s) ^ k • y ∈ Z := by
  obtain ⟨a, e⟩ := f.exists_ψ (c.map J)
  obtain ⟨Z, compact, meets⟩ := GaussianFoundations.Ideles.exists_compact Ω
  have pos := finrank_pos (R := F) (M := Ω)
  obtain ⟨b, real, one⟩ : ∃ b, f.turn b = b ∧ ∀ i, inorm ((a * b ^ finrank F Ω) i) = 1 := by
    refine ⟨fun i => realIdele Ω (Real.log (inorm (a i)) / finrank F Ω), funext fun i => Units.ext (show adeleMap f.Θ _ = _ from
      GaussianFoundations.Ideles.Adele.ext (by simp [-Prod.algebraMap_apply, arch_adeleMap]) fun w => by simp [ev_adeleMap rfl]), fun i => ?_⟩
    have := GaussianFoundations.Ideles.inorm_pos (a i)
    simp [← Real.exp_nat_mul, mul_div_cancel₀, pos.ne', Real.exp_neg, Real.exp_log this, this.ne']
  refine ⟨_, f.commute_down b, by simpa [real] using (f.down_turn (x := 1) (by simpa) b).symm, _, (Set.finite_Ico (0 : ℤ) (finrank F Ω)).isCompact_biUnion fun j _ =>
    (isCompact_univ_pi fun _ : ι => compact).image ((f.continuous_down.smul (continuous_const (y := y))).const_smul ((t * f.down b) ^ j)), fun k => ?_⟩
  choose q m using fun i => meets _ ((map_zpow inorm _ (k / finrank F Ω)).trans (by rw [one i, one_zpow]))
  refine Set.mem_biUnion (x := k % finrank F Ω) ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
    ⟨(a * b ^ finrank F Ω) ^ (k / finrank F Ω) * fun i => diag (q i), fun i _ => m i, ?_⟩
  change (t * f.down b) ^ (k % finrank F Ω) • f.down _ • y = _
  rw [map_mul, mul_smul, down_smul, map_zpow, map_mul, f.down_eq e, map_pow, ← (f.commute c (f.commute_down b)).mul_pow, ← zpow_natCast, ← zpow_mul,
    smul_smul, ← zpow_add, Int.emod_add_mul_ediv]

theorem toral (fix : ϑ γ = γ) : Toral ϑ l γ y fun t => t.1.1 ∈ Algebra.adjoin 𝔸[F] {γ.1.1} ∧ ∃ Z, IsCompact Z ∧ ∀ k : ℤ, t ^ k • y ∈ Z := by
  let T := (Subgroup.centralizer {γ}).copy {t | Commute t γ} (Set.ext fun _ => Subgroup.mem_centralizer_singleton_iff.symm)
  have stable (t) (c : Commute t γ) : Commute (ϑ t) γ := by simpa only [fix] using c.map ϑ
  have turn (a) : f.down (f.turn a) = ϑ (f.down a) := by simpa using f.down_turn (x := 1) (by simpa) a
  have one {a t} (e : f.ψ a = J t) (h : twistedNorm ϑ t l = 1) (i) : twistedNorm (adeleMap f.Θ) (a i).1 (orderOf f.Θ) = 1 := by
    rw [f.good.order, ← twistedNorm_turn, (map_eq_one_iff _ f.injective).1 ((f.ψ_twistedNorm fix e).trans (by rw [h, map_one]))]; rfl
  have cob {a b t} (e : f.ψ a = J t) (h : ∀ i, (a i).1 * adeleMap f.Θ (b i : 𝔸[Ω]ˣ) = b i) : t ^ finrank F Ω * ϑ (f.down b) = f.down b := by
    rw [← f.down_eq e, ← turn, ← map_mul]; exact congrArg _ (funext fun i => Units.ext (h i))
  have pos := f.good.prime.pos.trans_eq f.good.order.symm
  refine ⟨f.commute, fun {a b} ca cb fa fb e => ?_, fun {a b} ca cb e => ?_, fun {t} c e => ?_⟩
  · have rat {t} (m : t ∈ T ⊓ MulAction.stabilizer _ y) : ∃ q : ι → Ωˣ, f.ψ (fun i => diag (q i)) = J t := by
      obtain ⟨a, e⟩ := f.exists_ψ (Commute.map m.1 J)
      obtain ⟨q, rfl⟩ := (f.mem_rational (a := a)).1 (by simpa [e] using f.smul_eq.1 m.2)
      exact ⟨q, e⟩
    refine (exists_coboundary (H := T ⊓ MulAction.stabilizer _ y) (fun _ p _ q => f.commute p.1 q.1) (fun t m => ⟨stable t m.1, f.smul_eq.2 ?_⟩) f.coprime
      (fun t m h => ?_) ⟨ca, fa⟩ ⟨cb, fb⟩ e).imp fun s => and_assoc.1
    all_goals obtain ⟨q, e⟩ := rat m
    · simpa [f.ψ_turn (x := 1) (by simpa), e, f.map_extend] using (f.mem_rational (a := f.turn fun i => diag (q i))).2
        ⟨fun i => .map f.Θ.toMonoidHom (q i), funext fun i => Units.ext (adeleMap_algebraMap f.Θ (q i)).symm⟩
    choose p hp using fun i => hilbert90_field pos (c := q i) (AdeleRing.algebraMap_injective (𝓞 Ω) Ω
      ((map_twistedNorm _ (fun _ => (adeleMap_algebraMap ..).symm) ..).trans ((one e h i).trans (map_one _).symm)))
    exact ⟨_, ⟨f.commute_down _, f.down_smul p⟩, cob e fun i => by simp only [GaussianFoundations.Ideles.diag_val, adeleMap_algebraMap, ← map_mul, hp]⟩
  · obtain ⟨t, ct, rfl⟩ := exists_coboundary (H := T) (fun _ p _ => f.commute p) stable f.coprime (fun t m h =>
      let ⟨a, e⟩ := f.exists_ψ (Commute.map m J); ⟨_, f.commute_down _, cob e fun i => (hilbert90_idele pos (one e h i)).choose_spec⟩) ca cb e
    obtain ⟨s, cs, fs, bounded⟩ := f.exists_bounded fix ct
    exact ⟨t * s, .mul_left ct cs, ⟨f.mem_adjoin (.mul_left ct cs), bounded⟩, by simp [fs, mul_assoc, (f.commute cs ca).left_comm]⟩
  · obtain ⟨a, h⟩ := f.exists_ψ (c.map J)
    have : twistedNorm f.turn a l = fun i => diag (f.z i) := f.injective (by rw [f.ψ_twistedNorm fix h, e, ψ_apply, f.conj])
    choose q hq using fun i => f.good.hasse (f.fix i) ((f.twistedNorm_turn a i).symm.trans congr(($this i).1))
    obtain ⟨i, j, e⟩ := exists_powers (H := T) (fun _ p _ => f.commute p) stable f.coprime (f.commute_down fun i => diag (q i)) (Commute.refl γ) fix <| by
      rw [← map_twistedNorm _ turn, ← f.down_eq f.conj]
      exact congrArg _ (funext fun i => Units.ext <| by
        rw [twistedNorm_turn, GaussianFoundations.Ideles.diag_val, ← map_twistedNorm _ fun _ => (adeleMap_algebraMap ..).symm, hq]; rfl)
    refine ⟨_, (MulAction.stabilizer _ y).mul_mem (zpow_mem (f.down_smul q) i) (zpow_mem (f.smul_eq.2 ?_) j), e⟩
    simpa only [map_mul, map_inv, ψ_apply, f.conj] using f.mem_rational.2 ⟨f.z, rfl⟩

theorem exists_root (big : Large G l) (fix : x * ϑ γ * x⁻¹ = γ) (c : Commute t γ) (ft : x * ϑ t * x⁻¹ = t) (m : t ∈ principal G F M) :
    ∃ s, Commute s γ ∧ twistedNorm (x * ϑ · * x⁻¹) s l = t ∧ ∀ g, g * t * g⁻¹ ∈ principal G F M → g * s * g⁻¹ ∈ principal G F M := by
  obtain ⟨a, e⟩ := f.exists_ψ (c.map J)
  have : f.turn a = a := f.injective (by rw [f.ψ_turn fix, e, ← map_extend, ← map_inv, ← map_mul, ← map_mul, ft])
  obtain ⟨b, norm, sub⟩ := f.good.exists_root big (z := a) (fun i => congr(($this i).1)) (g := f.k) (Set.mem_of_eq_of_mem e ((map_mem_principal _).2 m))
  let σ := (MulAut.conj x).toMonoidHom.comp ϑ
  obtain ⟨i, j, h⟩ := exists_powers (σ := σ) (H := (Subgroup.centralizer {γ}).copy {t | Commute t γ} (Set.ext fun _ => Subgroup.mem_centralizer_singleton_iff.symm))
    (fun _ p _ => f.commute p) (fun t c => (congrArg (Commute (σ t)) fix).mp (Commute.map c σ)) f.coprime (f.commute_down b) c ft <| by
      rw [← map_twistedNorm (θ' := σ) _ (f.down_turn fix), ← f.down_eq e]
      exact congrArg _ (funext fun i => Units.ext ((f.twistedNorm_turn b i).trans (norm i)))
  refine ⟨_, ((f.commute_down b).zpow_left i).mul_left (c.zpow_left j), h, fun g m =>
    ((principal G F M).comap (MulAut.conj g).toMonoidHom).mul_mem (zpow_mem ?_ i) (zpow_mem (Subgroup.mem_comap.2 m) j)⟩
  refine (map_mem_principal _).1 (f.down_mem (g := g) (fun _ _ => (map_mem_principal _).2) ?_)
  replace m : J _ ∈ _ := (map_mem_principal _).2 m
  simpa [ψ_apply, mul_assoc] using sub (J g * f.k) (by simpa [← e, ψ_apply, mul_assoc] using m)

end Frame
end ArthurParameters.Change.Norms
