import Gln.ArtinConjecture.AllFields.Complexes.Boundary.ZetaOnEnds
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.LatticeCount.Main
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.LeviZeta
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.LeviFactorisation
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Bd
open Matrix Ch ArtinAllFields.Cx Lc
open Kron (IsTest IsDist kuhn)
open Zeta (Hyp)
variable {p n : ℕ} [Fact p.Prime] [NeZero n] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} (b : Bool)

theorem LatticeCount₂.bigSys_eq (S) :
    bigSys R (scL n X S) (leviFib n K) = (leviFib n K).sys (fun γ (h : LA n K → R) a => h ((X.emb γ.1, X.emb γ.2)⁻¹ * a)) (schwartzSpan₂ R _) := by
  have : (big (scL n X S)).fns R = schwartzSpan₂ R _ := Submodule.ext fun ψ =>
    .trans ⟨fun h => ⟨h.1, h.2.1, Set.subset_univ _⟩, fun h => ⟨h.1, h.2, fun v (e : v = 1) x => by rw [e, mul_one]⟩⟩ (Sol.mem_Sc (h := ψ)).symm
  rw [bigSys, this]
  refine congrArg ((leviFib n K).sys · (schwartzSpan₂ R (LA n K))) (funext₃ fun γ ψ x => ?_)
  rw [MonoidHom.comp_apply, MonoidHom.inl_apply, Scal.rep_apply, map_one, mul_one]; rfl

theorem LatticeCount₂.cls_sol {M : Type} [AddCommGroup M] (T : _ → LeviMatrix₅ n K → _ → R) (S j f e) (η : _ → _ → M) :
    (parFib n K b).cls f (parabolicLattice₃ X b S j) (cup e η fun t => sol X b T ((t.map Vx.g).map (·, j.g))) (fun _ => 1) =
      (parFib n K b).cls f (fun z : _ × LA n K => (X.cell b z.1 z.2 * part S (X.emb j.g)) • (cong p K (n + 1) : Set (GA K (n + 1))))
        (cup e η fun t h m => integ (tau X b T ((t.map Vx.g).map (·, j.g)) m) fun w => h (w, m)) fun _ => (1 : R) := by
  have a (x : AdelicParabolicSubgroup n X b) : parabolicLattice₃ X b S j x = (x.1 * part S (X.emb j.g)) • (cong p K (n + 1) : Set (GA K (n + 1))) := rfl
  unfold sol
  simp only [Fib.cls, cup, a, parabolicCell_val₂]

theorem LatticeCount₂.isSolenoid (nil : IsNilpotent (p : R)) {T : _ → LeviMatrix₅ n K → _ → R} (hT : IsRadTrace X b T) {t : Fin (2 * (deg K * n)) → Fin n → K}
    {L : AddSubgroup (Fin n → Af K)} {r} (δ) (per : ∀ m, kuhn (fun s => tau X b T (s.map (·, δ)) m L) (fun I => rad b (∑ i ∈ I, t i)) = r) :
    IsSolenoid X b t L r fun s => tau X b T (s.map (·, δ)) := by
  refine ⟨fun _ => tau_dist hT _, fun _ => tau_smooth hT nil _, fun s m U t => (ArtinSoluble.Z.K.cob_map _ (tau X b T · m U) s).symm.trans (tau_closed hT _ _ t),
    fun γ h s m U t => .trans ?_ (tau_left hT ⟨γ, h⟩ t), per⟩
  rw [show el X (ql b ⟨γ, h⟩) = (split b γ).2.map X.emb X.emb from rfl]
  simp only [List.map_map, Function.comp_def, Prod.mk_mul_mk, one_mul]

theorem LatticeCount₂.exists_class (nil : IsNilpotent (p : R)) {f : LeviFamily₂ n K} (hf : IsLFund X f) {T : _ → LeviMatrix₅ n K → _ → R} (hT : IsRadTrace X b T) {r}
    (hr : HasPeriod X b T r) : ∃ u : ℤ_[p]ˣ, ∀ S j, ∃ y, (parFib n K b).cls (parFund n X b) (parabolicLattice₃ X b S j)
      (cup (2 * (deg K * n)) (fun t => (bigSys R (scL n X S) (leviFib n K)).of (t.map (leviFramedVertex b))) fun t => sol X b T ((t.map Vx.g).map (·, j.g))) (fun _ => 1) =
        (u.val • r) • (leviFib n K).cls f (scL n X S).lat (bigSys R (scL n X S) (leviFib n K)).of 1 + d y := by
  obtain ⟨one, t, V, hV, ht, e⟩ := hr
  obtain ⟨L, l, hl, per⟩ := exists_period hT nil hV ht
  refine (solenoid b nil hf t L l hl one).imp fun u H S j => ?_
  rw [bigSys_eq, cls_sol]
  exact H _ (isSolenoid b nil hT j.g fun m => (per _ m).trans e) (part S (X.emb j.g))

theorem LatticeCount₂.dist_prod {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [T2Space A] [T2Space B] {ν : Set A → R} {μ : Set B → R}
    (dν : IsDist .univ ν) (d : IsDist .univ μ) : IsDist .univ fun U : Set (A × B) => integ ν fun a => μ {y | (a, y) ∈ U} := fun U V u v dj => by
  have t {U : Set (A × B)} (u : IsTest .univ U) (a) : IsTest .univ {y | (a, y) ∈ U} :=
    have c := u.isClopen.preimage (.prodMk_right a)
    ⟨(u.1.image continuous_snd).of_isClosed_subset c.1 fun y h => ⟨_, h, rfl⟩, c.2, Set.subset_univ _⟩
  have s {U : Set (A × B)} (u : IsTest .univ U) : IsSch .univ fun a => μ {y | (a, y) ∈ U} := by
    convert isSchwartz_integral (fun _ => d) (fun _ _ => .const _) (IsSch.ite u (1 : R)) using 2 with a
    exact ((integ_ite d.empty _ (1 : R)).trans (mul_one _)).symm
  exact (congrArg (integ ν) (funext fun a => d _ _ (t u a) (t v a) (dj.preimage (Prod.mk a)))).trans (integ_add dν (s u) (s v))

theorem counting (nil : IsNilpotent (p : R)) {f : LeviFamily₂ n K} (hf : IsLFund X f) {T : _ → LeviMatrix₅ n K → _ → R} (hT : IsRadTrace X b T) {r} (hr : HasPeriod X b T r)
    {c c₁ c₂} (hc : X.IsKernel c) (h₁ : X.IsKernel c₁) (h₂ : X.IsKernel c₂) (ex : (parSite n R X b).IsExact (c - inflKer X b T (prodKer c₁ c₂))) :
    ∃ u : ℤ_[p]ˣ, ∀ S S' (H : Hyp n R X S) χ, Ok H χ S' → ∀ (ι : Type) [Fintype ι] (la) (la₁ la₂ : ι → (Af K)ˣ → R), IsClassFn S' la →
      (∀ i, IsClassFn S' (la₁ i) ∧ IsClassFn S' (la₂ i)) → (∀ x y, la (x * y) = ∑ i, la₁ i x * la₂ i y) →
      Htpy R 0 (toLev b H χ S' ∘ parZeta X S' b (inflKer X b T (prodKer c₁ c₂)) la _)
        (⇑((u.val • r) • leviZeta X S' (lcoef H χ) (X.allow S H.𝓘) f (prodKer c₁ c₂) fun x y => eps p .univ R x⁻¹ * la (x * y)) ∘ toLev b H χ S') := by
  refine (LatticeCount₂.exists_class b nil hf hT hr).imp fun u hu S S' H χ h ι _ la la₁ la₂ hl cl sum => ?_
  have pr (x : Kˣ) : eps p .univ R (princ x) = 1 := by simpa [LatticeCount₂.eps_part ∅] using eps_princ (p := p) (R := R) .univ x
  have cl' (i) : IsClassFn S' (fun x => eps p .univ R x⁻¹ * la₁ i x) ∧ IsClassFn S' (la₂ i) := by
    simp only [map_inv]
    exact ⟨⟨(eps_smooth (p := p) (.univ : Set (Pl K)) nil).comp₂ (cl i).1.smooth (·⁻¹.val * ·), fun x u => by rw [(cl i).1.princ]; simp [pr],
      fun x u k => by rw [(cl i).1.unram x u k, map_mul, eps_unit _ _ h.lev.wild k, mul_one]⟩, (cl i).2⟩
  have e : (fun x y => ∑ i, eps p .univ R x⁻¹ * la₁ i x * la₂ i y) = fun x y => eps p .univ R x⁻¹ * la (x * y) := by
    simp only [sum, Finset.mul_sum, mul_assoc]
  have P := LeviKunneth.isPairing h cl' h₁ h₂
  have Z := LeviKunneth.zeta_eq h cl' h₁ h₂ hf
  rw [e] at P Z
  rw [Z]
  refine LatticeCount₂.Data.htpy (cL := prodKer c₁ c₂) ⟨hT, hl, fun s => LatticeCount₂.dist_prod (h₁.1.dist _ trivial) (h₂.1.dist _ trivial),
    LatticeCount₂.cochain_of_exact (Md.par_cochain hc.1) ?_ ex, h.isPar_mid b, ⟨_, (h.isPar_mid b).isPull hl⟩, h.isMap b, Md.count_lin, fun _ => h.unr b,
    fun k m => h.unr true ((mem_mcoef ..).2 (by simpa [tw] using m))⟩ P (fun _ _ _ _ => rfl) (C := LeviKunneth.push (prodKer c₁ c₂)) (fun _ _ _ => rfl)
    (LeviKunneth.isCocycle H χ h₁ h₂) hf _ (hu S')
  ext; simp [inflKer, prodKer, cup, h₁.1.nil, integ]

end ArtinAllFields.Bd
