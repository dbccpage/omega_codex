import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.PoitouTate
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.DeepPrimes
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Bundles.Basic

namespace ArtinAllFields.AppS.Points
open ArtinSoluble Matrix
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {S T Z : Set (Place p)} {σ : Type} {v : σ → Place p}
  {w : Place p} {τ φ : K.toSubgroup} {A κ ι : Type} [CommRing A] [Field κ] [Algebra A κ] [Fintype ι] [DecidableEq ι]
  {ρ : MatRep K.toSubgroup ι κ} {h y : K.toSubgroup → ι → κ}

omit [Fact p.Prime] in
theorem isReps_add (hS : IsStable K S) (hv : IsReps K S v) (hw : w ∉ S) :
    IsReps K (S ∪ w.prime K) fun i : Option σ => i.elim w v where
  mem | none => .inr (Place.mem_prime_self _ _) | some i => .inl (hv.mem i)
  surj z := by
    rintro (a | a)
    · obtain ⟨i, a⟩ := hv.surj z a
      exact ⟨some i, a⟩
    · exact ⟨none, a⟩
  inj
    | none, none, _, _, _ => rfl
    | none, some j, g, hg, (e : g • w = v j) => (hw ((hS.smul_mem_iff hg).1 (e ▸ hv.mem j))).elim
    | some i, none, g, hg, (e : g • v i = w) => (hw (e ▸ hS g hg _ (hv.mem i))).elim
    | some i, some j, g, hg, e => congrArg some (hv.inj i j g hg e)

theorem τ_mem (hw : w ∉ S) (hq : Marked.IsDeep ⟨w, τ, φ⟩ K) : τ ∈ inertiaOff K S := ⟨w, hw, hq.isTau.1.1⟩

theorem fixed_τ (hρ : ρ.IsRep A S) (hw : w ∉ S) (hq : Marked.IsDeep ⟨w, τ, φ⟩ K) (hh : h ∈ ρ.cocycles A T) :
    ρ φ *ᵥ h τ = h τ := by
  have := Bundle.rel hq hh
  simp only [Lines.inK_coe] at this
  rw [hρ.unr _ (τ_mem hw hq), one_mulVec, add_comm] at this
  exact (add_left_cancel this).symm

variable [CA.IsCNL A]

theorem lower (hρ : ρ.IsRep A S) (hw : w ∉ S) (hq : Marked.IsDeep ⟨w, τ, φ⟩ K) (hh : h ∈ ρ.cocycles A (S ∪ w.prime K))
    (h0 : h τ = 0) : h ∈ ρ.cocycles A S :=
  Lines.lower hh (fun g hg x => by rw [MatRep.lin_apply, hρ.unr g hg, one_mulVec])
    fun _ a b => ⟨_, hq, hw, a.resolve_left b, by simpa only [Lines.inK_coe] using h0⟩

theorem cocycles_add (hρ : ρ.IsRep A S) (hw : w ∉ S) (hq : Marked.IsDeep ⟨w, τ, φ⟩ K) (he : (1 - ρ φ).det ≠ 0) :
    ρ.cocycles A (S ∪ w.prime K) = ρ.cocycles A S :=
  le_antisymm (fun _ hh => lower hρ hw hq hh (eq_zero_of_mulVec_eq_zero he (by
    rw [sub_mulVec, one_mulVec, fixed_τ hρ hw hq hh, sub_self]))) (MatRep.cocycles_mono Set.subset_union_left)

theorem mem_trivialOn (hρ : ρ.IsRep A S) (hw : w ∉ S) (hq : Marked.IsDeep ⟨w, τ, φ⟩ K) (he : (1 - ρ φ).det ≠ 0)
    (hh : h ∈ ρ.cocycles A S) : h ∈ trivialOn ρ.lin (w.prime K) := by
  obtain ⟨x, hx⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 he.isUnit) (-h φ)
  rw [sub_mulVec, one_mulVec, ← neg_sub, neg_inj] at hx
  have H : ∀ g : K.toSubgroup, g • w = w → h g = ρ g *ᵥ x - x :=
    Bundle.eq_on_D hq hh (hρ.cobd x) (by simp [IsContCocycle.unr hh _ (τ_mem hw hq), hρ.unr _ (τ_mem hw hq)])
      (by simp only [Lines.inK_coe]; exact hx.symm)
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨_, IsContCocycle.trivial_smul hh H ⟨g, hg⟩⟩

theorem selmerCocyclesTrivialOn_add (hρ : ρ.IsRep A S) (hw : w ∉ S) (hq : Marked.IsDeep ⟨w, τ, φ⟩ K) (he : (1 - ρ φ).det ≠ 0) :
    ρ.selmerCocyclesTrivialOn A (S ∪ w.prime K) Z = ρ.selmerCocyclesTrivialOn A S Z ∧
      ρ.selmerCocyclesTrivialOn A (S ∪ w.prime K) (Z ∪ w.prime K) = ρ.selmerCocyclesTrivialOn A S Z := by
  unfold MatRep.selmerCocyclesTrivialOn
  rw [cocycles_add hρ hw hq he]
  exact ⟨rfl, le_antisymm (fun _ a => ⟨a.1, fun z b => a.2 z (.inl b)⟩)
    fun _ a => ⟨a.1, fun z b => b.elim (a.2 z) (mem_trivialOn hρ hw hq he a.1 z)⟩⟩

theorem unram_of_orth [Fintype σ] (hK : TotallyComplex K.toSubgroup) (hS : IsLevel K S) (hv : IsReps K S v) (hρ : ρ.IsRep A S)
    (hw : w ∉ S) (hq : Marked.IsDeep ⟨w, τ, φ⟩ K) (hu : w.I ≤ K) {ℓ : ι → κ} (hℓ : IsLineMat 1 (ρ φ) ℓ 0 0)
    (hh : h ∈ ρ.cocycles A S) (hf : ℓ ⬝ᵥ h φ ≠ 0) (hy : y ∈ (ρ.tate A).cocycles A (S ∪ w.prime K))
    (ho : ∑ i, Tate.pair A (Tate.loc (v i) h) (Tate.loc (v i) y) = 0) : y ∈ (ρ.tate A).cocycles A S := by
  have hρ' := hρ.tate hS.pPlaces_subset
  have fix := fixed_τ hρ' hw hq hy
  obtain ⟨ψ⟩ := padicHom_nonempty (A := A) hρ.p_mem
  have h0 : Tate.pair A (Tate.loc w h) (Tate.loc w y) = 0 := by
    have := Tate.sum_pair (M := κ) hK (hS.union (w.isPrimeSet_prime K)) (isReps_add hS.stable hv hw)
      (hρ.mono Set.subset_union_left) (MatRep.cocycles_mono Set.subset_union_left hh) hy
    rw [Fintype.sum_option] at this
    exact (eq_neg_of_add_eq_zero_left this).trans (neg_eq_zero.2 ho)
  have h1 : ψ (w.tame τ) • Tate.pair A (Tate.loc w h) (Tate.loc w y) =
      Tate.md A (h τ) (ρ.tate A τ *ᵥ y φ) - Tate.md A (h φ) (ρ.tate A φ *ᵥ y τ) :=
    (hρ.isTate w).pair_deep (Tate.loc_mem hh _) (Tate.loc_mem hy _) (τ := ⟨τ, w.I_le_D hq.isTau.1.1, τ.2⟩)
      (φ := ⟨φ, hq.isFrob.mem_D, φ.2⟩) hq hu ψ
  rw [h0, smul_zero, Tate.md_eq_dotProduct, Tate.md_eq_dotProduct, IsContCocycle.unr hh _ (τ_mem hw hq), fix, zero_dotProduct, zero_sub,
    zero_eq_neg] at h1
  obtain ⟨e, e1, e2⟩ := hℓ.exists_fixed
  have t1 := Bundle.tate_φ (ρ := ρ) (A := A) hq
  have t2 := Bundle.tate_mulVec (ρ := ρ) (A := A) hq (l := ℓ)
  simp only [Lines.inK_coe] at t1 t2
  have hl : IsLineMat 1 (ρ.tate A φ) e 0 0 := t1 ▸ hℓ.dual (by rw [← map_mul]; simp) e1 e2
  have h2 := Bundle.eq_smul_of_fixed hl ⟨(dotProduct_comm _ _).trans e1, t2 (by simpa using hℓ.vecMul_φ)⟩ fix
  rw [h2, dotProduct_smul, dotProduct_comm _ ℓ, smul_eq_mul] at h1
  exact lower hρ' hw hq hy (by rw [h2, (mul_eq_zero.1 h1).resolve_right hf, zero_smul])

end ArtinAllFields.AppS.Points
