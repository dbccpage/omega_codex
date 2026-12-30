import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Zeta
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Integration
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Components
import Gln.ArtinConjecture.AllFields.Chains.PullbackFace
import Gln.ArtinConjecture.AllFields.Chains.Cuts.Collar
noncomputable section
open scoped Classical
open Matrix Function
namespace ArtinAllFields.Cx.Ab
open Ch Lc
open Kron (IsTest IsDist)
open ArtinSoluble.Z.K (prism cob_map cob_congr cob_mul cob_smul map_cob map_prism)
variable {p N g : ℕ} {K R W M I J V V' 𝒜 : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] [AddCommGroup M]
  (X : Side p K) (S : Set (Pl K)) (𝒮 : Submodule R (GA K N → W))

theorem prism_nat {f g : V → I} {f' g' : V' → J} (h : V' → V) (k : J → I) (c : List I → M) {s : List V'}
    (e : ∀ x ∈ s, f (h x) = k (f' x) ∧ g (h x) = k (g' x)) : prism f g c (s.map h) = prism f' g' (fun t => c (t.map k)) s := by
  induction s generalizing c with
  | nil => rfl
  | cons x s ih =>
    obtain ⟨a, b⟩ := List.forall_mem_cons.1 e
    simp only [List.map_cons, prism, a, ih _ b, List.map_map, List.map_congr_left (f := g ∘ h) (g := k ∘ g') fun x m => (b x m).2]

variable (N) in
def invs : Set (Mat K N N) := {y | ∀ v ∈ S, ev v y.det ≠ 0}

theorem ev_det (a : GA K N) (v) : ev v a.val.det ≠ 0 := (a.det.isUnit.map (ev v)).ne_zero
theorem moveMatrix_mem_invertibles_iff {γ y} : X.mvMat γ y ∈ invs N S ↔ y ∈ invs N S := by simp [invs, Side.mvMat, ev_det, -coe_units_inv]
theorem mvMat_one (y : Mat K N N) : X.mvMat 1 y = y := by simp [Side.mvMat]
theorem mvMat_mul (γ δ) (y : Mat K N N) : X.mvMat (γ * δ) y = X.mvMat γ (X.mvMat δ y) := by simp [Side.mvMat, Matrix.mul_assoc, -coe_units_inv]

def testFunctionsOnInvertibles : Submodule R (Pt N N K → W) := schwartzTensor _ 𝒮 ⊓ vanish R W {z | z.2 ∉ invs N S}

def pushforwardIntegral (μ : List V → Set (Mat K N N) → R) (r : List V) (h : Pt N N K → W) (a : GA K N) : W := integ (μ r) fun y => h (a, y)

structure IsSrc (Ψ : Sys R (GeneralLinearOver K N) J (GA K N → W)) (pr : J → SubspaceFlagVertex K N) : Prop where
  valid : Ψ.Valid
  act : ∀ γ j, pr (Ψ.act γ j) = γ • pr j
  null : ∀ s, ∀ b ∈ Ψ.null s, b = 0
  sub : Ψ.sub = fun _ => 𝒮 := by rfl
  ρ : Ψ.ρ = (X.sys 𝒮 .univ).ρ := by rfl

structure IsLabel (act : GeneralLinearOver K N → J → J) (α : GeneralLinearOver K N →* Equiv.Perm 𝒜) (good : Set 𝒜) (e : J → Set (GA K N) → 𝒜) : Prop where
  inj : ∀ j, Injective (e j)
  good : ∀ j, ∀ x ∈ X.good, e j x ∈ good
  eqv : ∀ j γ x, e j (X.latAct γ x) = α γ (e j x)
  inv : ∀ γ j, e (act γ j) = e j

theorem null_of_bd {s} (h : (tits K N).bd s) (f) : f ∈ (X.sys 𝒮 ∅).null s := fun a m => by
  obtain ⟨F, x, y, h⟩ := h
  simpa [Side.Allows, x, y] using m F h

variable {S 𝒮} in
theorem isSch {h} (m : h ∈ testFunctionsOnInvertibles S 𝒮) (a) : IsSch (invs N S) fun y => h (a, y) :=
  { isSch_section_of_mem_tests m.1 a with sub := fun y n => by_contra fun k => n (m.2 (a, y) k) }

variable [Fact p.Prime] [Algebra ℤ_[p] R]

abbrev big (𝔉 : Fib (GeneralLinearOver K N) I) (Ψ : Sys R (GeneralLinearOver K N) J (GA K N → W)) := PullbackFace.tot 𝔉 Ψ (X.corr N 𝒮 .univ).ρ (testFunctionsOnInvertibles S 𝒮)

structure IsKer (act : GeneralLinearOver K N × GeneralLinearOver K N → V → V) (μ : List V → Set (Mat K N N) → R) : Prop where
  dist : ∀ r, IsDist (invs N S) (μ r)
  eqv : ∀ γ r U, IsTest (invs N S) U → X.orientationGenerator R (X.emb γ.1) (X.emb γ.2) * μ (List.map (act γ) r) (X.mvMat γ '' U) = μ r U

variable {X S 𝒮} {U₁ U₂ : Subgroup (GA K N)} {Φ : Mat K N N → R} {la : (Af K)ˣ → R} {𝔉 : Fib (GeneralLinearOver K N) I} {Ψ : Sys R (GeneralLinearOver K N) J (GA K N → W)}

theorem zker_eq_zero_of_not_mem_invs {b : GA K N → W} {z : Pt N N K} (n : z.2 ∉ invs N S) : X.zetaKernel S U₂ Φ la b z = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun x => if_neg fun e => n fun v m => by
    have := congrArg (fun a : Mat K N N => (a.map (ev v)).det) e
    simp only [map_idem_smul, if_pos m] at this
    simp only [← RingHom.mapMatrix_apply, ← RingHom.map_det, det_mul] at this
    exact fun o => ev_det x.out v (by rw [this, map_mul, o, zero_mul])

theorem valid_big [NeZero N] (u : (X.sys 𝒮 .univ).Valid) (v : 𝔉.Valid) (w : Ψ.Valid) : (big X S 𝒮 𝔉 Ψ).Valid := by
  have c := X.correspondenceSystem_valid (N₂ := N) u
  refine ⟨fun _ => Prod.ext (v.act_one _) (w.act_one _), fun _ _ _ => Prod.ext (v.act_mul ..) (w.act_mul ..),
    fun _ _ e => Prod.ext (v.free _ _ (congrArg Prod.fst e)) (w.free _ _ (congrArg Prod.snd e)), c.lin, c.ρ_one, c.ρ_mul, fun _ _ _ _ => le_rfl,
    fun t s _ l x m => PullbackFace.mem_null.2 ((PullbackFace.mem_null.1 m).imp_left (v.bd_anti (List.map_subset _ l))),
    fun γ _ h m => ⟨c.sub_act γ [] h m.1, fun z n => smul_eq_zero_of_right _ (m.2 _ (mt (moveMatrix_mem_invertibles_iff X S).1 n))⟩,
    fun γ r h m => PullbackFace.mem_null.2 ((PullbackFace.mem_null.1 m).imp (fun b => ?_) fun e => by rw [e]; exact (c.lin γ).map_zero)⟩
  simpa [comp_def] using v.bd_act γ.1 _ b

theorem isPull [NeZero N] {c : Ker N N K R} (h : X.IsZetaDatum S U₁ U₂ Φ c la) {π pr α good} {e : J → _ → 𝒜} (v : 𝔉.Valid) (w : IsSrc X (coef S U₂ π) Ψ pr)
    (L : IsLabel X Ψ.act α good e) : 𝔉.IsPull α good Ψ (big X S (coef S U₁ π) 𝔉 Ψ) X.mv (X.zetaKernel S U₂ Φ la) fun j z => e j (X.zetaLattice S U₁ (pr j) z) := by
  have T := h.isTransfer (π := π) (A := .univ) subset_rfl fun _ _ _ _ => trivial
  refine ⟨w.valid, valid_big T.valid v w.valid, fun _ => rfl, by simp [Side.mv, mvMat_one], fun _ _ _ => by simp [Side.mv, mvMat_mul, mul_assoc],
    fun γ y => ⟨.smulOfUnit (eps p X.P R (X.cls (X.emb γ.2) ^ N / X.cls (X.emb γ.1) ^ N)), fun h =>
      congrArg (X.orientationGenerator R (X.emb γ.1) (X.emb γ.2) • h ·) (by simp [Side.mv, ← mvMat_mul, mvMat_one])⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [w.sub, w.ρ]
  · exact fun _ _ => T.lin [default] (by simp)
  · exact fun γ j => T.eqv γ.1 γ.2 (pr j)
  · exact fun j b m z n => (T.lat (pr j) b m z n).imp (L.good j _) fun k γ => by rw [L.inv, w.act, ← L.eqv]; exact congrArg _ (k γ.1 γ.2)
  · intro s ne b m
    obtain ⟨Q, k⟩ := T.fin (s.map pr) (by simpa) b m
    exact ⟨Q.image (List.zipWith e s), fun z n => (k z n).imp fun γ m => Finset.mem_image.2 ⟨_, m, by simp [List.zipWith_map_right, L.eqv]⟩⟩
  · intro s b m a r ne _ le
    obtain ⟨z, rfl⟩ | k := em (∃ z, s.map (fun j => e j (X.zetaLattice S U₁ (pr j) z)) = a); swap
    · simp [not_exists.1 k, ← Pi.zero_def]
    refine ⟨?_, fun y n => Set.indicator_apply_eq_zero.2 fun _ => zker_eq_zero_of_not_mem_invs n⟩
    simpa [(L.inj _).eq_iff] using T.sub (s.map pr) (fun e => by simp_all) b m ((s.map pr).map (X.zetaLattice S U₁ · z))
  · exact fun s b _ a r _ _ _ k => PullbackFace.mem_null.2 (k.imp_right fun n => by rw [w.null s b n, (T.lin [default] (by simp)).zero]; simp)

namespace IsKer
section
variable {act : GeneralLinearOver K N × GeneralLinearOver K N → V → V} {act' : GeneralLinearOver K N × GeneralLinearOver K N → V' → V'} {μ μ' : List V → Set (Mat K N N) → R} (h : IsKer X S act μ)
include h

theorem add (h' : IsKer X S act μ') : IsKer X S act fun r U => μ r U + μ' r U :=
  ⟨fun r => (h.dist r).add (h'.dist r), fun γ r U t => by rw [mul_add, h.eqv γ r U t, h'.eqv γ r U t]⟩

theorem comap (f : V' → V) (e : ∀ γ v, f (act' γ v) = act γ (f v)) : IsKer X S act' fun r => μ (r.map f) :=
  ⟨fun _ => h.dist _, fun γ r => by simpa only [List.map_map, comp_def, e] using h.eqv γ (r.map f)⟩

protected theorem cob : IsKer X S act fun r U => cob (μ · U) r :=
  ⟨fun _ => .cob fun t _ => h.dist t, fun γ r U t => by simp only [cob_map, ← cob_mul, h.eqv γ _ U t]⟩

protected theorem prism (f g : V' → V) (e : ∀ γ v, f (act' γ v) = act γ (f v)) (e' : ∀ γ v, g (act' γ v) = act γ (g v)) :
    IsKer X S act' fun r U => prism f g (μ · U) r := by
  refine ⟨fun r U U' a b c => ?_, fun γ r U t => ?_⟩
  · rw [← sub_eq_iff_eq_add, ← ArtinSoluble.Z.K.prism_sub]; simp [h.dist _ U U' a b c]
  · rw [prism_nat _ (act γ) _ fun v _ => ⟨e γ v, e' γ v⟩]
    exact (map_prism (AddMonoidHom.mulLeft (X.orientationGenerator R (X.emb γ.1) (X.emb γ.2))) ..).trans (by simp [h.eqv γ _ U t])

theorem cob_push {x} (m : x ∈ testFunctionsOnInvertibles S 𝒮) (r) : cob (pushforwardIntegral μ · x) r = pushforwardIntegral (fun r U => cob (μ · U) r) r x :=
  funext fun a => (ArtinSoluble.Z.K.cob_apply ..).trans (integ_cob (fun t _ => h.dist t) (isSch m a)).symm

theorem push_mem {x} (m : x ∈ testFunctionsOnInvertibles S 𝒮) (r) : pushforwardIntegral μ r x ∈ 𝒮 := integ_section_mem_of_mem_tests (h.dist r) m.1 fun z n => by_contra fun k => n (m.2 z k)

theorem push_lin (r) : LinOn (testFunctionsOnInvertibles S 𝒮) (pushforwardIntegral μ r) :=
  ⟨fun _ x _ y => funext fun a => integ_add (h.dist r) (isSch x a) (isSch y a), fun c _ x => funext fun a => integ_smul (h.dist r) (isSch x a) c⟩
end

variable {μ : List (I × J) → Set (Mat K N N) → R} (h : IsKer X S (fun γ => Prod.map (𝔉.act γ.1) (Ψ.act γ.2)) μ) (q : I → SubspaceFlagVertex K N)
  (act : ∀ γ i, q (𝔉.act γ i) = γ • q i) (bd : ∀ t, 𝔉.bd t → (tits K N).bd (t.map q))
include h act bd

theorem isCap : (big X S 𝒮 𝔉 Ψ).IsCap (X.sys 𝒮 ∅) Prod.fst (q ·.1) g (pushforwardIntegral μ) := by
  refine ⟨fun _ _ => act .., fun t _ => h.push_lin t, fun γ t _ x m => funext fun a => ?_, fun _ t _ _ _ m => h.push_mem m t, fun s t _ _ x _ n => ?_⟩
  · have s := isSch m ((X.emb γ.1)⁻¹ * a)
    obtain ⟨u, e⟩ : IsUnit (X.orientationGenerator R (X.emb γ.1) (X.emb γ.2)) := Units.isUnit _
    rw [pushforwardIntegral, ← integ_image (e := X.mvMat γ) fun y => ⟨X.mvMat γ⁻¹ y, by simp [← mvMat_mul, mvMat_one]⟩]
    simp only [PullbackFace.tot_ρ, Side.corr_ρ, Side.mv, ← mvMat_mul, inv_mul_cancel, mvMat_one, Prod.fst_inv, map_inv, ← e]
    rw [integ_congr (μ' := fun U => u⁻¹.val * μ t U) (s.const_smul _) fun U k _ => by rw [← h.eqv γ t U k, ← e, u.inv_mul_cancel_left]; rfl,
      integ_mul_left (h.dist t).empty (s.const_smul _), integ_smul (h.dist t) s, smul_smul, u.inv_mul, one_smul]; rfl
  · obtain n | rfl := PullbackFace.mem_null.1 n
    · exact null_of_bd X 𝒮 (by simpa [comp_def] using bd _ n) _
    · rw [(h.push_lin (𝒮 := 𝒮) t).zero]; exact zero_mem _

theorem isCocycle (cl : ∀ r U, IsTest (invs N S) U → cob (μ · U) r = 0) : (big X S 𝒮 𝔉 Ψ).IsCocycle (X.sys 𝒮 ∅) Prod.fst (q ·.1) g (pushforwardIntegral μ) :=
  ⟨h.isCap q act bd, fun _ t _ _ _ m a _ => (congrFun (h.cob_push m t) a).trans (integ_eq_zero (isSch m a) fun U k _ => cl t U k)⟩

end ArtinAllFields.Cx.Ab.IsKer
