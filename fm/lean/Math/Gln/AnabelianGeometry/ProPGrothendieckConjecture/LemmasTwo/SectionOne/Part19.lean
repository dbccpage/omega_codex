import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Assembly

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open ProPGrothendieck.CuspidalExtension Filter Topology Function
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
theorem cuspLikeOnePlaceToAll_of (rg : RetractionAndMarks) (rm : QuotientMarking) (rt : RetractionClaim) (sq : SubquotientClaim) (lq : SecondCurveClaim) (lm : FirstCurveClaim) (vq : LocalDataTransfer) (vl : ThirdCurveClaim) (tf : CurveAtEachPlace₂) (rk : OnlyMarksPreserved) : CuspLikeOnePlaceToAll := by
  intro p _ n l K Ω P E D _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Y O ι p2 a lc z0 lx ι' y yO ke d w od hw hu
  obtain ⟨ρ, r, -, hy⟩ := rg p n P X.S l D Y O a d od
  have nd : Y.MapsToNode d ρ := rt p n l K Ω P E D X Y O ι p2 a lc d ρ od r
  obtain ⟨cp, mk⟩ := rm p n P X.S l D Y O a d ρ od r nd
  obtain ⟨mc, fin⟩ := hy ⟨y, yO⟩ w hw hu
  refine (fin ?_).1
  have oO : IsOpen (O : Set P) := (AbsoluteGenusZero.layersGenusZero_holds p n P X.S O a.1).1.1
  have sec : ∀ x, ρ ⟨Y.i x, a.2.1 x⟩ = x := fun x => r.2.1 x _ rfl
  obtain ⟨κ, ka⟩ := AbsoluteGenusZero.cuspidalActionExists_of_layersGenusZero AbsoluteGenusZero.layersGenusZero_holds p n K Ω P E X p2
  have ev : ∀ᶠ e in 𝓝 (1 : E), ∃ σ, Y.T.HasCuspExponent σ (cy p K Ω (X.π e)) ∧ ∀ u : O, ∃ v : O, X.j v = e * X.j u * e⁻¹ ∧ ρ v = σ (ρ u) := by
    filter_upwards [(ka.2 O a.1).mem_nhds (show AbsoluteGenusZero.CuspidalAut.PreservesLayerAndCuspClasses (κ 1) O from (map_one κ).symm ▸ AbsoluteGenusZero.kp_one₂ O)] with e he
    obtain ⟨σ, s, -, t⟩ := mk (κ e) he
    exact ⟨σ, (ka.1 e).2 ▸ s, fun u => ⟨⟨(κ e).1.1 u, he.mem u.2⟩, (ka.1 e).1 u, t u _ rfl⟩⟩
  obtain ⟨k, E', _, _, _, X', fd, hS, sQ⟩ := sq p 0 (n + 2) K Ω P E X p2 (by omega) 0 (l + 2 + 1) D Y.T O ρ oO r.1 (fun x => ⟨_, sec x⟩) ev
  have : NumberField k := NumberField.of_module_finite K k
  have : IsAlgClosure k Ω := ⟨IsAlgClosure.isAlgClosed K, inferInstance⟩
  have lx' : LocalExtensionCondition X' := lq p 0 (n + 2) K Ω P E X p2 (by omega) 0 (l + 2 + 1) D E' k O X' ρ fd sQ (hS ▸ cp) lx
  have V := vq p 0 (n + 2) K Ω P E X p2 (by omega) 0 (l + 2 + 1) D E' k O X' ρ fd sQ
  have lc' : IsLocalCurveAction X' ι (CuspGroups₄ X'.S) id := hS ▸ (V ι).2 (Y.i.toMonoidHom.codRestrict O a.2.1) (CuspGroups₄ Y.T) (Y.i.continuous.subtype_mk _) sec lc
  have gm := z0 l k Ω D E' X' (CuspGroups₄ X'.S) p2 rfl (lm p 0 (l + 2) k Ω D E' X' p2 (by omega) lx') (vl p l k Ω D E' X' p2 ι lc')
  have lc2 : IsLocalCurveAction X' ι' (CuspGroups₄ X'.S) id := tf p 0 (l + 2) k Ω D E' X' p2 (by omega) (CuspGroups₄ X'.S) ι' gm
  rw [← hS]
  refine rk p 0 (l + 2) k Ω D E' X' p2 (by omega) D (MonoidHom.id D) (CuspGroups₄ X'.S) ι' continuous_id injective_id lc2 _ mc ?_
  filter_upwards [(V ι').1 ⟨y, yO⟩ ke] with z hz m c hc
  obtain ⟨q, x, hx, e⟩ := hz m
  have h : x = c (ρ ⟨y, yO⟩) := X'.inj (e.trans (hc _).symm)
  exact ⟨q, h ▸ hx⟩
end ProPGrothendieck.MotivicMarkedExtensions
