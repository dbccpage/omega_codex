import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Plucker.Vector
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.SelmerVanishing.LocalConditions
namespace ArtinSoluble.L.Rep.Patch
open Matrix Lines
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {A k ν : Type} [CommRing A] [CA.IsCNL A] [Field k] [Algebra A k]
  [Fintype ν] [DecidableEq ν] {S : Set (Place p)} {W : MatRep K.toSubgroup ν k} {E : ImagQuad p}

theorem exists_kill {𝒞 l} (h𝒞 : W.SeesPairs A S 𝒞 l) (hE : K ≤ E.E) (hS : Tame K S) (hW : W.IsRep A S) (hp : HasNoResidualInvariantsAboveP A W)
    {w : Marked p} (hw : w.IsDeep K) (hwI : w.w.I ≤ K) (hwS : w.w ∈ S)
    (reg : ∀ v ∈ S \ w.w.prime K, localInv W.lin v = ⊥ ∧ localInv (W.tate A).lin v = ⊥)
    {e : Fin (2 * half K ν) → Chain K k ν} (he : Indep A W e) {a : Matrix (Fin (half K ν)) (Fin (2 * half K ν)) k} (ha : plucker₂ a ≠ 0) :
    ∃ (n : ℕ) (Q : Fin n → Marked p), (∀ i, Q i ∈ 𝒞) ∧ IsNew K S Q ∧
      ∀ h ∈ W.selmerCocyclesTrivialOn A (S ∪ primes K Q) ((S \ pPlaces p) \ w.w.prime K), h (inK K w.τ) = 0 →
        (∀ i, l ⬝ᵥ h (inK K (Q i).φ) = 0) → (a *ᵥ fun i => (e i).sum fun g b => b ⬝ᵥ h g) = 0 →
        h ∈ LinearMap.range (cobd W.lin) := by
  have inv : W.lin.invariants = ⊥ := eq_bot_iff.2 fun x hx => by
    obtain ⟨v, hv⟩ : (pPlaces p).Nonempty := E.P_nonempty.mono E.P_subset
    let f := algebraMap k (IsLocalRing.ResidueField k)
    have : f ∘ x = 0 := (hp v hv).1.le fun g _ => funext fun i =>
      (f.map_mulVec (W g) x i).symm.trans (congrArg f (congrFun (hx g) i))
    exact funext fun i => (map_eq_zero f).1 (congrFun this i)
  let τ := inK K.toSubgroup w.τ
  let φ := inK K.toSubgroup w.φ
  let ev := LinearMap.pi fun i => Point.ev (e i)
  have hev (h) : ev h = fun i => (e i).sum fun g b => b ⬝ᵥ h g := funext fun i => Point.ev_apply _ _
  let C := W.selmerCocyclesTrivialOn A .univ ((S \ pPlaces p) \ w.w.prime K) ⊓ LinearMap.ker (LinearMap.proj τ) ⊓ LinearMap.ker (a.mulVecLin ∘ₗ ev)
  let V₀ := LinearMap.eqLocus (W.lin τ) .id
  let δ : V₀ →ₗ[k] V₀ := (W.lin φ - 1).restrict fun x (hx : W τ *ᵥ x = x) => by
    change W τ *ᵥ (W φ *ᵥ x - x) = W φ *ᵥ x - x
    rw [mulVec_sub, mulVec_mulVec, ← map_mul, Bundle.τ_mul_φ hw, map_mul, ← mulVec_mulVec, hx]
  let f : C →ₗ[k] V₀ := (LinearMap.proj φ).restrict fun h hh => by
    have := Bundle.rel hw hh.1.1.1
    rwa [show h (inK _ w.τ) = 0 from hh.1.2, zero_add, mulVec_zero, add_zero] at this
  let g : C →ₗ[k] LinearMap.ker a.mulVecLin := ev.restrict fun h hh => hh.2
  obtain ⟨n, Q, h1, h2, -, h3⟩ := SelmerVanishing.of_map h𝒞 hS.odd hE hS.level hW inv hwS C (fun _ h => h.1.1.1)
    (g.prod ((LinearMap.range δ).mkQ ∘ₗ f)) (fun h h0 v hv => by
      obtain ⟨g0, f0⟩ := Prod.ext_iff.1 h0
      by_cases vp : v ∈ pPlaces p
      · exact he.trivialOn hS hW hp (E := k) (T := .univ) (h := h.1) h.2.1.1.1
          (congrFun ((hev h).symm.trans (congrArg Subtype.val g0))) v vp
      by_cases vw : v ∈ w.w.prime K
      swap; exact h.2.1.1.2 v ⟨⟨hv, vp⟩, vw⟩
      obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).1 f0
      obtain ⟨y, hy, rfl⟩ := vw
      exact ⟨_, IsContCocycle.trivial_smul h.2.1.1.1 (Bundle.eq_on_D (S := S) hw h.2.1.1.1 (hW.cobd x.1)
        (Eq.trans h.2.1.2 (sub_eq_zero.2 x.2).symm) (congrArg Subtype.val hx).symm) ⟨y, hy⟩⟩) (by
      have d1 := δ.finrank_range_add_finrank_ker
      have d2 := (LinearMap.range δ).finrank_quotient_add_finrank
      have d3 : Module.finrank k (LinearMap.ker δ) ≤ Module.finrank k (localInv W.lin w.w) := by
        rw [← Submodule.finrank_map_subtype_eq]
        refine Submodule.finrank_mono ?_
        rintro _ ⟨x, hx, rfl⟩
        exact Bundle.mem_localInv_of hW hw x.2 (sub_eq_zero.1 (congrArg Subtype.val (LinearMap.mem_ker.1 hx)))
      have d4 := a.mulVecLin.finrank_range_add_finrank_ker
      obtain ⟨I, hI⟩ := Function.ne_iff.1 ha
      have d5 := (rank_of_isUnit (a.submatrix id I) ((isUnit_iff_isUnit_det _).2 (Ne.isUnit hI))).ge.trans (a.rank_submatrix_le _ _)
      rw [Fintype.card_fin, Matrix.rank] at d5
      rw [Module.finrank_fin_fun] at d4
      rw [Module.finrank_prod]
      omega)
  exact ⟨n, Q, h1, h2, fun h hh t0 f0 a0 => h3 h hh.1
    ⟨⟨⟨MatRep.cocycles_mono (Set.subset_univ _) hh.1, hh.2⟩, t0⟩, by rw [← hev] at a0; exact a0⟩ f0⟩

end ArtinSoluble.L.Rep.Patch
