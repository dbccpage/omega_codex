import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.LocalFactors.InvarianceOfFactors
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.Places
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalParameters.FamilyOfForm
import Gln.ArtinConjecture.GaloisFields.LFunctions.FactorComparison.Main
import Gln.ArtinConjecture.GaloisFields.LFunctions.InducedFunctionalEquation.TrivialFamily
import Gln.ArtinConjecture.GaloisFields.LFunctions.CriticalFunctionalEquation.Contragredient
noncomputable section
namespace ArtinSoluble.X.D10.InducedFactors
open ArtinGalois.Par NumberField Polynomial Filter
open LocalCorrespondence (WD lf)
open ArtinSoluble.Main.LayerFamilies (pl)
open ArtinSoluble.Z (Form resDeg)
open ArtinGaloisProofs.InductionFunctionalEquation (fib mem_fib)
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

variable (F) in
structure Std where
  D : ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.Ms (lf v)
  Φ : ∀ v : RamanujanSelberg.Pl F, (lf v).W
  std : StdPsi D
  frob : IsGeometricFrobeniusFamily Φ

open Classical in
def wtAt (τ : F →+* ℂ) (c : ℤ × ℂ) : ℂ := c.2 + (if τ = (InfinitePlace.mk τ).embedding then c.1 else -c.1 : ℤ) / 2

theorem wt_ind {φ : Fam K} {θ : Fam F} (h : Ind φ θ) (τ : K →+* ℂ) (hw hv) {c} (m : c ∈ φ.co (.mk τ) hw) :
    ∃ d ∈ θ.co (.mk (τ.comp (algebraMap F K))) hv, wtAt (τ.comp (algebraMap F K)) d = wtAt τ c := by
  suffices ∃ d ∈ ArtinGalois.Aut.orient (.mk (τ.comp (algebraMap F K))) (.mk τ) (φ.co _ hw), wtAt (τ.comp (algebraMap F K)) d = wtAt τ c from
    this.imp fun d => .imp_left fun m => by
      rw [h.2.2]; exact Multiset.mem_sum.2 ⟨⟨.mk τ, rfl⟩, by simp, by rwa [dif_pos hw]⟩
  have a : _ ≠ _ := mt ComplexEmbedding.isReal_iff.2 (InfinitePlace.not_isReal_of_mk_isComplex hw)
  have b : _ ≠ _ := mt ComplexEmbedding.isReal_iff.2 (InfinitePlace.not_isReal_of_mk_isComplex hv)
  obtain e | e := InfinitePlace.embedding_mk_eq τ <;> obtain k | k := InfinitePlace.embedding_mk_eq (τ.comp (algebraMap F K)) <;>
    simp only [ArtinGalois.Aut.orient, wtAt, e, k, ComplexEmbedding.conjugate_comp, a.symm, b, b.symm, if_true, if_false]
  exacts [⟨_, m, rfl⟩, ⟨_, Multiset.mem_map_of_mem _ m, by simp⟩, ⟨_, Multiset.mem_map_of_mem _ m, rfl⟩, ⟨_, m, rfl⟩]

structure Model (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec) (A : Std F) where
  f : RamanujanSelberg.Form F
  x : ℝ
  H : RamanujanSelberg.Pl F → ℂ[X]
  γ : RamanujanSelberg.Pl F → ℂ → ℂ
  wt : (F →+* ℂ) → Finset ℤ
  sph : ArtinGalois.Aut.Sph f.φ
  euler : ∀ {φ}, OfForm r f φ → ∀ w (s : ℂ), (H w).eval (((lf w).q : ℂ) ^ (-s)) = (φ.fin w).WeilDeligneLFactorInv (A.Φ w) (s + x)
  gamma : ∀ {φ}, OfForm r f φ → ∀ {w V}, (φ.fin w).IsDual V → ∀ s,
    γ w s = (φ.fin w).eps ε (A.Φ w) (A.D w).ψ (s + x) * (φ.fin w).WeilDeligneLFactorInv (A.Φ w) (s + x) / V.WeilDeligneLFactorInv (A.Φ w) (1 - (s + x))
  inf : ∀ {φ}, OfForm r f φ → ∀ τ hw k, k ∈ wt τ ↔ ∃ c ∈ φ.co (.mk τ) hw, wtAt τ c = k - x

theorem exists_model (lent : ArtinGalois.AutomorphicParameterComparison.Lent) (link : ArtinGalois.ZZ.Link) {a ε r} (L : LocalCorrespondence.IsLocalLanglandsData a ε r) (π : Form) (tc : ArtinGalois.ZZ.IsOverTotallyComplexField π)
    {K : IntermediateField ℚ Qb} [NumberField K] (e : π.K = K) (A : Std K) :
    ∃ M : Model ε r A, π.N = M.f.n ∧ (∀ v, π.euler (π.pl v) = M.H (pl K v)) ∧ (∀ v, π.gamma (π.pl v) = M.γ (pl K v)) ∧
      ∀ g : GQ, π.wt g = M.wt (Qb.toC.comp ((g : Qb →+* Qb).comp (algebraMap K Qb))) := by
  subst e
  obtain ⟨ρ, ψ, R⟩ := link a ε r L π tc
  have un {ρ' ψ'} (h : RepOf π.f ρ') (k : ρ'.Rec r ψ') := ((lent.fn.1.2.2 a ε r L).1 _ _ ρ R.cusp).2.2 ψ' ψ
    (ArtinGaloisProofs.e_comp.rep_unique lent.ck.1.2.1 lent.ck.1.2.2.1 h ⟨R.cusp, R.unit, R.sat⟩ ▸ k) R.par
  have sp {φ} (h : OfForm r π.f φ) {w V} (d : (φ.fin w).IsDual V) :
      FactorInvariance.Spec π w ⟨(lf w).q, (φ.fin w).WeilDeligneLFactorInv (A.Φ w), V.WeilDeligneLFactorInv (A.Φ w), (φ.fin w).eps ε (A.Φ w) (A.D w).ψ, (φ.fin w).Unr⟩ := by
    obtain ⟨n, _⟩ := φ
    obtain ⟨rfl : _ = n, ρ', ψ', h, k, x⟩ := h
    exact FactorInvariance.spec L ((R.fin _ _).2 (ArtinGaloisProofs.CriticalFormFunctionalEquation₂.iso_trans (x.1 w) ((un h k).1 w))) d (A.frob w)
      (ArtinGaloisProofs.CriticalFormFunctionalEquation₂.aux_std (ArtinGaloisProofs.LEpsilonFactorComparison₂.aux _ _ A.std A.frob) rfl w)
  refine ⟨⟨π.f, π.x, π.euler, π.gamma, π.weights, π.sph, fun h w => (sp h (FactorInvariance.exists_dual _).choose_spec).euler, fun h _ _ d => (sp h d).gamma, ?_⟩,
    rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  rintro ⟨n, _, _, co, _⟩ ⟨rfl : _ = n, ρ', ψ', h, k, x⟩ τ hw j
  obtain ⟨b, l, u, w, e⟩ := x.2.2 τ hw
  obtain ⟨i⟩ := (un h k).2 τ
  obtain ⟨l', u', c, m, -⟩ := R.inf τ
  have d : ArtinGaloisProofs.CriticalFormFunctionalEquation₂.Diag (ψ.inf τ) (b.map i.toLinearEquiv) l u := fun y z j e =>
    (i.toIntertwiningMap.isIntertwining _ _ y (b j)).symm.trans ((congrArg i.toLinearEquiv (w.1 y z j e)).trans (map_smul _ _ _))
  have : (co _ hw).map (wtAt τ) = (π.weights τ).val.map fun k : ℤ => (k : ℂ) - π.x := by
    rw [← m, ← ArtinGaloisProofs.CriticalFormFunctionalEquation₂.map_pair (ArtinGaloisProofs.CriticalFormFunctionalEquation₂.same_pairs d c) fun l u => u + l / 2]
    have s := Multiset.sum_map_singleton (Finset.univ.val.map fun i => (l i, u i))
    rw [Multiset.map_map] at s
    have := congrArg (Multiset.map fun c : ℤ × ℂ => c.2 + c.1 / 2) (e.trans s)
    unfold wtAt
    split_ifs at this ⊢ <;> simp only [Multiset.map_map] at this <;> exact this
  exact .trans (by simp [this]) (Multiset.mem_map (f := wtAt τ) (s := co _ hw))

theorem prod_fib {π π₁ : Form} [Algebra π.K π₁.K] [IsScalarTower π.K π₁.K Qb] {v} {s : Finset QPlace}
    (h : Set.BijOn π₁.pl s (π₁.pl '' {w | π.pl w = π.pl v})) {M : Type} [CommMonoid M] (g : RamanujanSelberg.Pl π₁.K → ℕ → M) :
    ∏ w ∈ s, g (pl π₁.K w) (resDeg π₁.G w / resDeg π.G w) = ∏ w ∈ fib (pl π.K v), g w (w.asIdeal.inertiaDeg (𝓞 π.K)) := by
  have un (w) : (pl π₁.K w).under (𝓞 π.K) = pl π.K w := IsDedekindDomain.HeightOneSpectrum.ext (Ideal.under_under (B := 𝓞 π₁.K) w.ideal)
  refine Finset.prod_nbij (pl π₁.K) (fun w m => ?_) h.2.1 (fun w m => ?_) fun w _ => congrArg _ ?_
  · obtain ⟨u, a, b⟩ := h.1 m
    exact mem_fib.2 ((congrArg _ b.symm).trans ((un u).trans a))
  · obtain ⟨w, rfl⟩ := ArtinSoluble.Main.LayerFamilies.place_surjective₃ w
    exact h.2.2 ⟨w, (un w).symm.trans (mem_fib.1 m), rfl⟩
  have q (π : Form) : (lf (pl π.K w)).q = w.char ^ resDeg π.G w := ArtinSoluble.Main.LayerFamilies.absNorm_place ..
  have e := ArtinGaloisProofs.InductionFunctionalEquation.q_over _ _ (un w)
  have l : 1 < (lf (pl π.K w)).q := NumberField.HeightOneSpectrum.one_lt_absNorm _
  simp only [q, ← pow_mul] at e l
  have n : resDeg π.G w ≠ 0 := fun z => by simp [z] at l
  rw [Nat.pow_right_injective ((Nat.one_lt_pow_iff n).1 l) e, Nat.mul_div_cancel_left _ n.bot_lt]

end ArtinSoluble.X.D10.InducedFactors
