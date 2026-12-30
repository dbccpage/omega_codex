import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.RowFaceData
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.RowTensor
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace
noncomputable section
open scoped Classical TensorProduct
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.Sh.PatchedKunneth.Row
open Function Ch _root_.ArtinAllFields.Cx
attribute [local instance] Dat.a Dat.m Dat.a₁ Dat.m₁ Dat.a₂ Dat.m₂
variable {p N M n n' : ℕ} [Fact p.Prime] {K R A H : Type} [Group H] [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [CommRing A] [Algebra ℤ_[p] A]
  {X : Side p K} {S : Set (Pl K)} {φ : R →+* A} {t : A}

def semi {V V' : Rep.{0} R H} (f : V ⟶ V') : Semi (.id R) V V' := ⟨f.hom.toLinearMap, Rep.hom_comm_apply f⟩

theorem exists_prod (V : RepCochainComplex R H) : ∃ (V₀ : Rep.{0} R H) (j : ∀ a, Semi (.id R) (V.X a) V₀) (q : ∀ a, Semi (.id R) V₀ (V.X a)) (U : Semi (.id R) V₀ V₀),
    (∀ a x, (q a).f ((j a).f x) = x) ∧ (∀ a x, (j _).f ((V.d a (a + 1)).hom x) = U.f ((j a).f x)) ∧ (∀ a y, (q _).f (U.f y) = (V.d a (a + 1)).hom ((q a).f y)) ∧
    ∀ x y, (∀ a, (q a).f x = (q a).f y) → x = y := by
  let ρ : Representation R H (∀ a, V.X a) := ⟨⟨fun g => .pi fun a => (V.X a).ρ g ∘ₗ .proj a, by ext; simp⟩, fun _ _ => by ext; simp⟩
  let U : Module.End R (∀ a, V.X a) := .pi fun a => (V.d (a - 1) a).hom.toLinearMap ∘ₗ .proj (a - 1)
  have e (a y) : U y (a + 1) = (V.d a (a + 1)).hom (y a) := congrArg (fun k => (V.d k (a + 1)).hom (y k)) (add_sub_cancel_right a 1)
  refine ⟨.of ρ, fun a => ⟨.single R (fun a => V.X a) a, fun g v => funext fun k => (Pi.apply_single (fun a => (V.X a).ρ g) (fun _ => map_zero _) a v k).symm⟩,
    fun a => ⟨.proj a, fun _ _ => rfl⟩, ⟨U, fun g v => funext fun a => Rep.hom_comm_apply (V.d (a - 1) a) g _⟩, fun a x => by simp, fun a x => funext fun k => ?_, e,
    fun _ _ => funext⟩
  obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  obtain rfl | ne := eq_or_ne k a
  · simp [e]
  · simp [e, ne]

theorem exists_poly {V : Rep.{0} R H} (U : Semi (.id R) V V) : ∃ (V' : Rep.{0} (Polynomial R) H) (w : Semi (algebraMap R _) V V'), Bijective w.f ∧
    ∀ x, w.f (U.f x) = (.X : Polynomial R) • w.f x := by
  let e := Module.AEval'.of U.f
  let ρ : Representation (Polynomial R) H (Module.AEval' U.f) := ⟨⟨fun g => LinearMap.ofAEval U.f (e.toLinearMap ∘ₗ V.ρ g) fun x =>
      (congrArg e (U.eqv g x).symm).trans (Module.AEval'.X_smul_of _ _).symm,
    LinearMap.ext fun x => LinearMap.congr_fun (map_one V.ρ) (e.symm x)⟩, fun g h => LinearMap.ext fun x => LinearMap.congr_fun (map_mul V.ρ g h) (e.symm x)⟩
  exact ⟨.of ρ, ⟨⟨⟨e, map_add e⟩, fun r x => (e.map_smul r x).trans (algebraMap_smul (Polynomial R) r (e x)).symm⟩, fun _ _ => rfl⟩, e.bijective,
    fun x => (Module.AEval'.X_smul_of _ _).symm⟩

section
variable {W W' : Type} [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module A W'] {π : Submodule R (GA K N → W)} {π' : Submodule A (GA K N → W')}

theorem sys_bij {w : W →ₛₗ[φ] W'} (bij : Bijective w) (h : ∀ f, w ∘ f ∈ π' ↔ f ∈ π) (𝒜₀ 𝒜) :
    Bijective (change w (X.sys (coef S (cong p K N) π) 𝒜) (X.sys (coef S (cong p K N) π') 𝒜)) ∧
    Bijective (change w (X.rel (coef S (cong p K N) π) 𝒜₀ 𝒜) (X.rel (coef S (cong p K N) π') 𝒜₀ 𝒜)) := by
  have c := Face.isChange_sys (X := X) (S := S) w fun f => (h f).2
  have z {x} := (map_eq_zero_iff w bij.1 (x := x)).1
  have sub (f) : w ∘ f ∈ coef S (cong p K N) π' → f ∈ coef S (cong p K N) π := fun ⟨a, b, c, C, k, e⟩ =>
    ⟨fun x => (h _).1 (a x), fun u m x => bij.1 (b u m x), c.mono fun _ k x => bij.1 (k x), C, k, fun x m => z (e x m)⟩
  have null {Z} (f : GA K N → W) (m : w ∘ f ∈ vanish A W' Z) : f ∈ vanish R W Z := fun y k => z (m y k)
  exact ⟨change_bij (c _) X.valid_sys X.valid_sys bij (fun _ => sub) fun _ => null,
    change_bij ⟨rfl, fun _ _ => rfl, fun s f k => ⟨(c ∅).sub s f k.1, (c _).null s f k.2⟩, (c _).null⟩ X.valid_rel X.valid_rel bij
      (fun _ f m => ⟨sub f m.1, null f m.2⟩) fun _ => null⟩

variable {δ : Fin N → (Af K)ˣ →* Rˣ} {δ' : Fin N → (Af K)ˣ →* Aˣ} (c : IsChar p S δ) (e : ∀ i a, Units.map φ.toMonoidHom (δ i a) = δ' i a)
include c

theorem char_comp (f : Fin n → Fin N) : IsChar p S (δ ∘ f) := ⟨c.lev, c.nil, fun _ => c.smooth _⟩

include e

theorem map_wt (t) : Units.map φ.toMonoidHom (X.wt S δ t) = X.wt S δ' t := by
  simp only [BorelIwasawa.wt_apply, map_mul, map_inv, map_prod, map_pow, e, Par.map_eps c.nil]

theorem comp_mem_flaggedFunctions (f) (m : f ∈ X.principalSeriesAt R S δ) : φ.toSemilinearMap ∘ f ∈ X.principalSeriesAt A S δ' := fun b t k a => by
  rw [← map_wt c e]; exact (congrArg φ (m b t k a)).trans (map_mul φ _ _)

variable {B : Blk N M K} (le : B.V ⊆ S) {V : Rep.{0} R (GA K M)} {V' : Rep.{0} A (GA K M)} (w : Semi φ V V')
include le

theorem par_eqv (g t x) : w.f (((X.wt S δ t)⁻¹ * Par.nu R X B g).val • V.ρ g x) = ((X.wt S δ' t)⁻¹ * Par.nu A X B g).val • V'.ρ g (w.f x) := by
  have : Units.map φ.toMonoidHom ((X.wt S δ t)⁻¹ * Par.nu R X B g) = (X.wt S δ' t)⁻¹ * Par.nu A X B g := by
    simp only [Par.nu_eq X (c.lev.finite.subset le), map_mul, map_inv, map_prod, map_pow, map_wt c e, Par.map_eps c.nil]
  rw [LinearMap.map_smulₛₗ, w.eqv, ← this]; rfl

theorem par_map (f) (m : f ∈ indSub (parRel X S δ B) V) : w.f ∘ f ∈ indSub (parRel X S δ' B) V' := by
  rw [Par.mem_par c.lev.finite le] at *
  exact ⟨fun a => congrArg w.f (m.off a), fun k a => (par_eqv c e le w ..).symm.trans (congrArg w.f (m.eqv k a)), m.sm.mono fun x k a => congrArg w.f (k a)⟩

theorem par_iff (inj : Injective w.f) (f) : w.f ∘ f ∈ indSub (parRel X S δ' B) V' ↔ f ∈ indSub (parRel X S δ B) V := by
  refine ⟨fun m => ?_, par_map c e le w f⟩
  rw [Par.mem_par c.lev.finite le] at *
  exact ⟨fun a => inj (m.off a), fun k a => inj ((par_eqv c e le w ..).trans (m.eqv k a)), m.sm.mono fun x k a => inj (k a)⟩

theorem cen_par (bij : Bijective w.f) {U : ℤ → Rep.{0} R (GA K M)} (q : ∀ a, Semi (.id R) V (U a)) (sep : ∀ x y, (∀ a, (q a).f x = (q a).f y) → x = y) {𝒵}
    (h : ∀ a, HasCen X S (indSub (parRel X S δ B) (U a)) 𝒵) : HasCen X S (indSub (parRel X S δ' B) V') (Prod.map id φ '' 𝒵) := by
  rintro _ ⟨z, k, rfl⟩ f m x
  obtain ⟨f, rfl⟩ := bij.2.comp_left f
  exact (w.f.map_smulₛₗ _ _).symm.trans (congrArg w.f (sep _ _ fun a =>
    (map_smul ..).trans (h a z k _ (par_map c (δ' := δ) (fun _ _ => rfl) le (q a) f ((par_iff c e le w bij.1 f).1 m)) x)))

omit e le
variable {δ' : Fin N → (Af K)ˣ →* (Polynomial R)ˣ} (e' : ∀ i a, Units.map (algebraMap R (Polynomial R)).toMonoidHom (δ i a) = δ' i a)
include e'

theorem hasCen_flagged_polynomial {𝒵} (h : HasCen X S (X.principalSeriesAt R S δ) 𝒵) : HasCen X S (X.principalSeriesAt (Polynomial R) S δ') (Prod.map id (algebraMap R _) '' 𝒵) := by
  rintro _ ⟨z, k, rfl⟩ f m x
  refine Polynomial.ext fun i => (Polynomial.coeff_C_mul _).trans (h z k (fun a => (f a).coeff i) (fun b t tri a => ?_) x)
  simp only [m b t tri a, ← map_wt c e']
  exact Polynomial.coeff_C_mul _

theorem exists_ord_chains_baseChange_polynomial : ∃ E : Polynomial R ⊗[R] (X.ord S δ ∅ R).Ch ≃ₗ[Polynomial R] (X.ord S δ' ∅ (Polynomial R)).Ch,
    ∀ y, E (1 ⊗ₜ y) = change (algebraMap R (Polynomial R)).toSemilinearMap _ _ y := by
  refine (X.exists_baseChange c supp_empty (δ' := δ') fun i x => congrArg Units.val (e' i _).symm).imp fun E h y => ?_
  induction y using Sys.Ch.ind with
  | add x y a b => simp only [TensorProduct.tmul_add, map_add, a, b]
  | of s f m => exact (h s f m).trans ((Face.isChange_sys (X := X) (S := S) _ (comp_mem_flaggedFunctions (X := X) c e') ∅).of m).symm
end

variable [NeZero n] [NeZero n'] {δ : Fin (n + n') → (Af K)ˣ →* Rˣ} {δ' : Fin (n + n') → (Af K)ˣ →* Aˣ} {B : Blk (n + n') M K}

variable (S B) in
inductive Kind
  | left (le : B.V ⊆ S) (B' : Blk n M K) (hV : B.V = B'.V) (ho : ∀ v ∈ B.V, B.o v = B'.o v)
  | right (le : B.V ⊆ S) (B' : Blk n' M K) (hV : B.V = B'.V) (ho : ∀ v ∈ B.V, B.o v = n + B'.o v)

variable (X) (c : IsChar p S δ) (c' : IsChar p S δ') (e : ∀ i a, Units.map φ.toMonoidHom (δ i a) = δ' i a) {V V₂ V₃ : Rep.{0} R (GA K M)} {V' : Rep.{0} A (GA K M)}

def flaggedDatum : Dat n n' R X S := ⟨X.principalSeriesAt R S δ, X.principalSeriesAt R S (δ ∘ Fin.castAdd n'), X.principalSeriesAt R S (δ ∘ Fin.natAdd n), (LinearMap.lsmul R R).flip, Face.isStep_flagged_pair c,
  Face.isProd_left _ (char_comp c _), .left _ (char_comp c _), Face.twSub_flagged_eq_flagged_eps_pow _⟩

variable (V) in
def dat : Kind S B → Dat n n' R X S
  | .left le B' hV ho => ⟨indSub (parRel X S δ B) V, indSub (parRel X S (δ ∘ Fin.castAdd n') B') V, X.principalSeriesAt R S (δ ∘ Fin.natAdd n), (LinearMap.lsmul R V).flip,
      Face.isStep_left c hV ho le V, Face.isProd_left _ (char_comp c _), .left _ (char_comp c _), rfl⟩
  | .right le B' hV ho => ⟨indSub (parRel X S δ B) V, X.principalSeriesAt R S (δ ∘ Fin.castAdd n'), indSub (parRel X S (δ ∘ Fin.natAdd n) B') V, .lsmul R V,
      Face.isStep_right c hV ho le V, Face.isProd_right (Face.isChar_factors c).1 _, .right (Face.isChar_factors c).1 _, Face.twSub_flagged_eq_flagged_eps_pow _⟩

def mor (w : Semi φ V V') : ∀ k : Kind S B, Mor φ (dat X c V k) (dat X c' V' k)
  | .left le _ hV _ => ⟨w.f, w.f, φ.toSemilinearMap, fun x r => w.f.map_smulₛₗ r x, par_map c e le w,
      par_map (char_comp c (Fin.castAdd n')) (δ' := δ' ∘ Fin.castAdd n') (fun _ => e _) (hV ▸ le) w,
      comp_mem_flaggedFunctions (R := R) (A := A) (φ := φ) (X := X) (char_comp c (Fin.natAdd n)) (δ' := δ' ∘ Fin.natAdd n) fun _ => e _⟩
  | .right le _ hV _ => ⟨w.f, φ.toSemilinearMap, w.f, w.f.map_smulₛₗ, par_map c e le w,
      comp_mem_flaggedFunctions (R := R) (A := A) (φ := φ) (X := X) (char_comp c (Fin.castAdd n')) (δ' := δ' ∘ Fin.castAdd n') fun _ => e _,
      par_map (char_comp c (Fin.natAdd n)) (δ' := δ' ∘ Fin.natAdd n) (fun _ => e _) (hV ▸ le) w⟩

abbrev mor₀ (w : Semi (.id R) V V₂) (k : Kind S B) := mor X c c (fun _ _ => rfl) w k

variable (k : Kind S B)

theorem one_eq : Mor.one = mor₀ X c (V := V) ⟨.id, fun _ _ => rfl⟩ k := by cases k <;> rfl

theorem square {u : Semi (.id R) V V₂} {v : Semi φ V₂ V'} {u' : Semi (.id R) V V₃} {v' : Semi φ V₃ V'} (h : ∀ x, v.f (u.f x) = t • v'.f (u'.f x)) :
    Square (mor₀ X c u k) (mor X c c' e v k) t (mor₀ X c u' k) (mor X c c' e v' k) := by
  cases k
  exacts [⟨h, t, 1, mul_one t, h, fun _ => (one_smul ..).symm⟩, ⟨h, 1, t, one_mul t, fun _ => (one_smul ..).symm, h⟩]

variable (C : RepCochainComplex R (GA K M))

def row (a : ℤ) : Mor (.id R) (dat X c (C.X a) k) (dat X c (C.X (a + 1)) k) := mor₀ X c (semi (C.d a (a + 1))) k

theorem exists_ends (b) : ∃ Z, Nonempty (Pres (M := fun a => (dat X c (C.X a) k).Z b) .univ (fun a => (row X c k C a).z b) 0 Z) :=
  exists_pres (fun _ => Dat.dgZ ..) (fun _ => Mor.hz ..) fun a x =>
    have : Square (row X c k C a) (row X c k C _) 0 (row X c k C a) (row X c k C _) :=
      square (φ := .id R) X c c (fun _ _ => rfl) k fun x => (congrArg (·.hom x) (C.d_comp_d a (a + 1) (a + 1 + 1))).trans (zero_smul ..).symm
    (this.z b x).trans (zero_smul ..)

theorem exists_big {𝒵₁ 𝒵₂} (h₁ : ∀ a, HasCen X S (dat X c (C.X a) k).π₀ 𝒵₁) (h₂ : ∀ a, HasCen X S (dat X c (C.X a) k).π₂ 𝒵₂) :
    ∃ (D₀ : _) (D' : Dat n n' (Polynomial R) X S), Nonempty (Big (D := fun a => dat X c (C.X a) k) (algebraMap R _) .X D₀ D' (row X c k C)) ∧
      HasCen X S D'.π₀ (Prod.map id (algebraMap R _) '' 𝒵₁) ∧ HasCen X S D'.π₂ (Prod.map id (algebraMap R _) '' 𝒵₂) := by
  obtain ⟨V₀, j, q, U, qj, ju, qu, sep⟩ := exists_prod C
  obtain ⟨V', w, bij, wU⟩ := exists_poly U
  obtain ⟨δ', c', e⟩ : ∃ δ' : Fin (n + n') → (Af K)ˣ →* (Polynomial R)ˣ, IsChar p S δ' ∧ ∀ i a, Units.map (algebraMap R (Polynomial R)).toMonoidHom (δ i a) = δ' i a :=
    let ψ := Units.map (algebraMap R (Polynomial R)).toMonoidHom
    ⟨fun i => ψ.comp (δ i), ⟨c.lev, by simpa using c.nil.map (algebraMap R (Polynomial R)), fun i => (c.smooth i).comp ψ⟩, fun _ _ => rfl⟩
  have e' {m} (f : Fin m → _) : ∀ i a, Units.map (algebraMap R (Polynomial R)).toMonoidHom ((δ ∘ f) i a) = (δ' ∘ f) i a := fun _ => e _
  have c₁ := char_comp c (Fin.castAdd n')
  have c₂ := char_comp c (Fin.natAdd n)
  refine ⟨dat X c V₀ k, dat X c' V' k, ⟨fun a => mor₀ X c (j a) k, fun a => mor₀ X c (q a) k, mor₀ X c U k, mor X c c' e w k, fun a => ?_,
    fun a => square (φ := .id R) X c c (fun _ _ => rfl) k fun x => (ju a x).trans (one_smul ..).symm, fun a => square (φ := .id R) X c c (fun _ _ => rfl) k fun x => (qu a x).trans (one_smul ..).symm, ?_, fun b => ?_, ?_⟩, ?_⟩
  · rw [one_eq]; exact square (φ := .id R) X c c (fun _ _ => rfl) k fun x => (qj a x).trans (one_smul ..).symm
  · rw [one_eq]; exact square X c c' e k wU
  all_goals obtain ⟨le, B', hV, _⟩ | ⟨le, B', hV, _⟩ := k <;> have le' : B'.V ⊆ S := hV ▸ le
  iterate 2 exact (sys_bij (X := X) (S := S) bij (par_iff (X := X) c e le w bij.1) _ _).2
  · obtain ⟨E, h⟩ := exists_ord_chains_baseChange_polynomial (X := X) c₂ (e' _)
    exact (tensor_bij (sys_bij (X := X) (S := S) bij (par_iff (X := X) c₁ (e' _) le' w bij.1) ∅ ∅).1 E h).1
  · obtain ⟨E, h⟩ := exists_ord_chains_baseChange_polynomial (X := X) c₁ (e' _)
    exact (tensor_bij (sys_bij (X := X) (S := S) bij (par_iff (X := X) c₂ (e' _) le' w bij.1) ∅ ∅).1 E h).2
  · exact ⟨cen_par c₁ (e' _) le' w bij q sep h₁, hasCen_flagged_polynomial c₂ (e' _) (h₂ 0)⟩
  · exact ⟨hasCen_flagged_polynomial c₁ (e' _) (h₁ 0), cen_par c₂ (e' _) le' w bij q sep h₂⟩

end ArtinAllFields.EF.Sh.PatchedKunneth.Row
