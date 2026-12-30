import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.GaloisNumbers.Determinant
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Bundles.OverLocalRing
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.GlobalCocycles
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles.Tr.SelmerSummand
open Matrix Lines Charts Function Rep Rep.Point KernelFrame ArtinSoluble.Bundle MatRep
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {A R k ν ι κ : Type} [CommRing A] [CA.IsCNL A] [CommRing R] [Algebra A R]
  [Field k] [Algebra A k] [Algebra R k] [IsScalarTower A R k] [IsLocalHom (algebraMap R k)]
  [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {E : ImagQuad p}
  {S T Z : Set (Place p)} {Q : ι → Marked p} {W : MatRep K.toSubgroup ν R} {ℓ : ι → ν → R} {h h' : K.toSubgroup → ν → R}

theorem lower (hh : h ∈ W.cocycles A T) (u : ∀ g ∈ inertiaOff K.toSubgroup S, W g = 1) (t : h ∈ trivialOn W.lin (T \ S)) : h ∈ W.cocycles A S := by
  refine ⟨hh.mul, hh.cont, fun g ⟨w, n, m⟩ => (em (w ∈ T)).elim (fun a => ?_) fun a => hh.unr g ⟨w, a, m⟩⟩
  obtain ⟨x, e⟩ := t w ⟨a, n⟩
  rw [e g (Place.mem_D.1 (w.I_le_D m)), lin_apply, u g ⟨w, n, m⟩, one_mulVec, sub_self]

theorem drop (hL : W.Lined A E S Z Q ℓ) (hh : h ∈ W.cocycles A (S ∪ primes K Q)) (le : S ⊆ T) (st : IsStable K T)
    (hs : ∀ i, (Q i).w ∉ T → ℓ i ⬝ᵥ h (inK K (Q i).τ) = 0) : h ∈ W.cocycles A T := by
  have a : IsContCocycle A W.lin _ h := hh
  refine ⟨a.mul, a.cont, ?_⟩
  rintro x ⟨w, hw, hx⟩
  by_cases hQ : w ∈ primes K Q
  swap
  · exact a.unr x ⟨w, fun b => b.elim (hw <| le ·) hQ, hx⟩
  obtain ⟨i, g, hg, rfl⟩ := Set.mem_iUnion.1 hQ
  have hq := hL.new.deep i
  lift g to K.toSubgroup using hg
  have hI : ((g⁻¹ * x * g : K.toSubgroup) : 𝔾 p) ∈ (Q i).w.I := Place.mem_I_smul.1 hx
  obtain ⟨y, hy, e⟩ := hq.isTau.I_le hq.moving (isClosed_map_subtype (H := a.zeros) a.cont.isClosed_zero)
    ⟨_, τ_eq_zero hL hh (hs i fun m => hw (st _ g.2 _ m)), Bundle.coe_τ hq⟩ ⟨hI, (g⁻¹ * x * g).2⟩
  obtain rfl : y = g⁻¹ * x * g := Subtype.ext e
  have := a.conj g (x := g⁻¹ * x * g) fun v => by
    rw [lin_apply, hL.rep.unr _ ⟨_, hL.new.not_mem i, hI⟩, one_mulVec]
  rw [show h (g⁻¹ * x * g) = 0 from hy, map_zero] at this
  simpa [mul_assoc] using this

theorem indep_comp {c : κ → Chain K R ν} (hc : Rep.Indep A W c) {e : ι → κ} (inj : Injective e) : Rep.Indep A W fun i => c (e i) :=
  let ⟨v, a, b, c⟩ := hc
  ⟨v ∘ e, fun _ => a _, fun _ _ => b _ _, fun i => (c (e i)).imp fun _ h => ⟨h.1, fun j k => (h.2 _ k).trans (by simp only [inj.eq_iff])⟩⟩

def mat (M : GModel A W T Z κ) (c : ι → Chain K R ν) : Matrix ι (Fin M.n ⊕ κ) R := .of fun k => (c k).sum fun g a => a ᵥ* M.u (M.z, g • M.z)

theorem model (hW : W.IsRep A T) (hZ : IsPrimeSet K Z) (inv : ∀ w ∈ Z, localInv W.lin w = ⊥) (M : GModel A W T Z κ) :
    ∃ co : _ → _, (∀ {ι : Type} (c : ι → Chain K R ν) x i, (mat M c *ᵥ x) i = Point.ev (c i) (co x)) ∧ (∀ x, M.B *ᵥ x = 0 → co x ∈ W.selmerCocyclesTrivialOn A T Z) ∧
      (∀ h ∈ W.selmerCocyclesTrivialOn A T Z, ∃ x y, M.B *ᵥ x = 0 ∧ h = co x + cobd W.lin y) ∧ ∀ x, M.B *ᵥ x = 0 → co x ∈ LinearMap.range (cobd W.lin) → x = 0 := by
  have sZ : ∀ g : K.toSubgroup, ∀ z ∈ Z, g • z ∈ Z := fun g => hZ.stable g g.2
  have P := M.presents R
  let co (x : Fin M.n ⊕ κ → R) (g : K.toSubgroup) := M.u (M.z, g • M.z) *ᵥ x
  have sy : ∀ x, M.B *ᵥ x = 0 → IsSymbol A W.lin (inertiaOff K T) Z fun t => M.u t *ᵥ x := fun x hx => P.1 hx
  have h1 : ∀ x, M.B *ᵥ x = 0 → co x ∈ W.selmerCocyclesTrivialOn A T Z := fun x hx =>
    ⟨(sy x hx).cocycle sZ M.mem, (sy x hx).mem_trivialOn sZ M.mem⟩
  have h2 : ∀ h ∈ W.selmerCocyclesTrivialOn A T Z, ∃ x y, M.B *ᵥ x = 0 ∧ h = co x + cobd W.lin y := fun h hh => by
    obtain ⟨n, v, hv⟩ := hZ.exists_reps
    obtain ⟨o, -⟩ := hv.surj _ M.mem
    choose y hy using fun i => hh.2 _ (hv.mem i)
    obtain ⟨b, hb, e⟩ := IsContCocycle.exists_symbol hh.1 hW.cobd (Selmer.mem_iff_of_reps hv hZ.stable)
      (fun i j g => hv.inj i j g g.2) y hy
    obtain ⟨x, hx, ex⟩ := P.2.2 hb
    refine ⟨x, y o - b (v o, M.z), hx, funext fun g => ?_⟩
    have a : co x g = b (M.z, g • M.z) := congrFun ex _
    rw [Pi.add_apply, a, cobd_apply, map_sub, hb.cocycle_eq sZ M.mem (hv.mem o)]
    linear_combination hb.eq_sub M.mem (hv.mem o) (sZ g _ (hv.mem o)) - e o o g
  have h3 : ∀ x, M.B *ᵥ x = 0 → co x ∈ LinearMap.range (cobd W.lin) → x = 0 := fun x hx ⟨y, hy⟩ => by
    have b := sy x hx
    have : ∀ z ∈ Z, M.u (z, M.z) *ᵥ x = y := fun z hz => sub_eq_zero.1 <| (Submodule.mem_bot R).1 <| (inv z hz).le fun g hg => by
      have := (congrFun hy g).trans (b.cocycle_eq sZ M.mem hz g)
      rw [hg, cobd_apply] at this
      rw [map_sub]; linear_combination -this
    refine P.2.1 hx (by simp) (funext fun ⟨z, z'⟩ => Eq.trans ?_ (mulVec_zero _).symm)
    by_cases h : z ∈ Z ∧ z' ∈ Z
    · exact (b.eq_sub M.mem h.1 h.2).trans (by rw [this z h.1, this z' h.2, sub_self])
    · exact b.zero _ _ h
  refine ⟨co, fun c x i => ?_, h1, h2, h3⟩
  show ((c i).sum fun g a => a ᵥ* M.u (M.z, g • M.z)) ⬝ᵥ x = _
  simp only [Point.ev_apply, Finsupp.sum, sum_dotProduct, co, dotProduct_mulVec]

theorem ker_of [IsLocalRing R] {B : Matrix κ (κ ⊕ ι) R} (h : ∀ i, ∃ x, ∀ j, (B *ᵥ x) j = if j = i then 1 else 0) : ∃ N : Matrix _ ι R, IsKer B N := by
  choose x e using h
  exact exists_isKer B (of x)ᵀ (Matrix.ext fun j i => e i j) Fintype.card_sum

variable (hL : W.Lined A E S Z Q ℓ) (hk : (W.base k).IsBundlePoint A S Q fun i => algebraMap R k ∘ ℓ i)
include hL hk

theorem exists_coboundary_add_of_sf_eq (a : h ∈ W.cocycles A (S ∪ primes K Q)) (b : h' ∈ W.cocycles A (S ∪ primes K Q)) (e : sf K Q ℓ h = sf K Q ℓ h') :
    ∃ x, h = cobd W.lin x + h' :=
  have s := (LinearMap.map_sub _ h h').trans (sub_eq_zero.2 e)
  have d := Submodule.sub_mem _ a b
  (local_injective hL hk R (h := h - h') ⟨d.mul, d.cont, d.unr⟩ (fun i => congrFun s (.inl i)) fun i => congrFun s (.inr i)).imp
    fun _ e => sub_eq_iff_eq_add.1 (funext e)

theorem strict : W.lineSpace A S (pPlaces p) Q ℓ = W.lineSpace A S E.ConjugatePlaces Q ℓ ⊓ W.lineSpace A S E.star.ConjugatePlaces Q ℓ := by
  ext v
  refine ⟨fun ⟨c, h, e⟩ => ⟨⟨c, ⟨h.1, fun z m => h.2 z m.1⟩, e⟩, c, ⟨h.1, fun z m => h.2 z m.1⟩, e⟩, fun ⟨⟨c, hc, e⟩, d, hd, e'⟩ => ⟨c, ⟨hc.1, fun z m => ?_⟩, e⟩⟩
  obtain n | n := em' (z ∈ E.P)
  · exact hc.2 z ⟨m, n⟩
  obtain ⟨x, rfl⟩ := exists_coboundary_add_of_sf_eq hL hk hc.1 hd.1 (e.trans e'.symm)
  exact (trivialOn W.lin _).add_mem (x := cobd W.lin x) (fun _ _ => ⟨x, fun _ _ => rfl⟩) hd.2 z (by simpa using n)

theorem dual_class {c : κ → Chain K R ν} (hc : Rep.Indep A W c) (i) :
    ∃ h ∈ W.cocycles A (S ∪ primes K Q), ∀ j, Point.ev (c j) h = if j = i then 1 else 0 := by
  obtain ⟨v, cy, inj, du⟩ := hc
  have (w : Place p) : ∃ h ∈ W.localOneCocycles A w, ∀ j, v j = w → ((c j).sum fun g a => a ⬝ᵥ h (inK _ g)) = if j = i then 1 else 0 := by
    obtain rfl | ne := eq_or_ne (v i) w
    exacts [du i, ⟨0, zero_mem _, fun j e => by simp [show j ≠ i from fun h => ne (h ▸ e)]⟩]
  choose z m e using this
  obtain ⟨h, a, b⟩ := local_onto hL hk R (σ := Set.range v) (↑) (by rintro ⟨_, j, rfl⟩; exact hL.bal.level.2 (cy j).1)
    (by rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ g m e; exact Subtype.ext (inj i j ⟨g, m, e⟩).symm) (z ·) fun w => ⟨(m w).mul, (m w).cont, (m w).unr⟩
  refine ⟨h, ⟨a.mul, a.cont, a.unr⟩, fun j => ?_⟩
  obtain ⟨x, hx⟩ := b ⟨_, j, rfl⟩
  rw [← e _ j rfl, show Point.ev (c j) h = Point.ev (c j) (h - cobd W.lin x) by rw [map_sub, mem_closed.1 (mem_closed'.2 (cy j).2.zero), sub_zero], Point.ev_apply]
  refine Finsupp.sum_congr fun g m => congrArg _ ?_
  have m : g.1 ∈ (v j).D ⊓ K.toSubgroup := ⟨(cy j).2.mem g m, g.2⟩
  rw [inK_of_mem m]; exact sub_eq_of_eq_add (hx ⟨_, m⟩)

theorem frame [IsLocalRing R] [IsArtinianRing R] (inv : ∀ w ∈ S \ pPlaces p, localInv W.lin w = ⊥)
    (triv : ∀ h ∈ W.cocycles A (S ∪ primes K Q), h ∈ trivialOn W.lin (S \ pPlaces p)) {c} (hc : Rep.Indep A W c) (M : LModel A W S Q) :
    ∃ (F : Matrix (ι ⊕ ι) ι R) (u : Rˣ), colSpan F = (W.cocycles A (S ∪ primes K Q) ⊓ ⨅ i, LinearMap.ker (Point.ev (c i))).map (sf K Q ℓ) ∧
      (∃ a, IsUnit (pluckerVector₂ F a)) ∧ ∀ J, M.num Q ℓ c J = u * pluckerVector₂ F (sel J) := by
  obtain ⟨co, val, h1, h2, h3⟩ := model (hL.rep.mono Set.subset_union_left) (hL.bal.level.1.diff (isLevel_pPlaces _).stable) inv M
  let s : ι ⊕ ι → Chain K R ν := Sum.elim (fun i => .single (inK K (Q i).τ) (ℓ i)) fun i => .single (inK K (Q i).φ) (ℓ i)
  have hs (x) : mat M s *ᵥ x = sf K Q ℓ (co x) := by ext (i | i) <;> exact (val ..).trans (Point.ev_single ..)
  have bd (x) : sf K Q ℓ (cobd W.lin x) = 0 := by ext (i | i) <;> simp [ρ_τ hL, dotProduct_mulVec, ℓ_φ hL]
  have cl (i) := mem_closed.1 (cycles_le_closed (mem_cycles_of_indep hc i))
  obtain ⟨m, Y, hm, ⟨D, DY⟩, eY, -⟩ := local_Y hL hk
  have e : Fin (half K ν) ⊕ ι ≃ Fin m := Fintype.equivFinOfCardEq (by simp [hm, half, ArtinSoluble.R.ModelComparison₂.half_index hL.bal.le]; ring)
  have sur := IsArtinian.surjective_of_injective_endomorphism (fromRows M.B (D.submatrix e id * mat M s)).mulVecLin <|
    (injective_iff_map_eq_zero _).2 fun x z => by
      have b : M.B *ᵥ x = 0 := funext fun i => congrFun z (.inl i)
      obtain ⟨y, hy⟩ := eY.le ⟨co x, ⟨(h1 x b).1, fun _ => False.elim⟩, rfl⟩
      rw [mulVecLin_apply, fromRows_mulVec, ← mulVec_mulVec, hs, ← hy] at z
      have : D *ᵥ Y *ᵥ y = 0 := funext (e.surjective.forall.2 fun i => congrFun z (.inr i))
      rw [mulVec_mulVec, DY, one_mulVec] at this
      exact h3 x b ((exists_coboundary_add_of_sf_eq hL hk (h1 x b).1 (zero_mem _) (by rw [← hy, this, map_zero, map_zero])).imp fun _ e => by rw [e, add_zero])
  obtain ⟨N, kN⟩ := ker_of (B := M.B) fun i => (sur (Sum.elim (if · = i then 1 else 0) 0)).imp fun _ e j => congrFun e (.inl j)
  obtain ⟨N', kN'⟩ := ker_of (B := mat M c * N) fun i => by
    obtain ⟨h, m, e⟩ := dual_class hL hk hc i
    obtain ⟨x, y, b, rfl⟩ := h2 h ⟨m, triv h m⟩
    obtain ⟨x, rfl⟩ := (kN.ker_iff x).1 b
    exact ⟨x, fun j => by rw [← e, map_add, cl, add_zero, ← mulVec_mulVec, val]⟩
  obtain ⟨u, hu⟩ := kN.det
  obtain ⟨u', hu'⟩ := kN'.det
  refine ⟨mat M s * N * N', u * u', le_antisymm ?_ ?_, ?_, fun J => ?_⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨co (N *ᵥ N' *ᵥ x), ⟨(h1 _ ((kN.ker_iff _).2 ⟨_, rfl⟩)).1, (Submodule.mem_iInf _).2 fun i => ?_⟩, by simp only [mulVecLin_apply, ← mulVec_mulVec, hs]⟩
    rw [LinearMap.mem_ker, ← val, mulVec_mulVec, (kN'.ker_iff _).2 ⟨_, rfl⟩]; rfl
  · rintro _ ⟨h, ⟨m, z⟩, rfl⟩
    obtain ⟨x, y, b, rfl⟩ := h2 h ⟨m, triv h m⟩
    obtain ⟨x, rfl⟩ := (kN.ker_iff x).1 b
    obtain ⟨x, rfl⟩ := (kN'.ker_iff x).1 (funext fun i => by rw [← mulVec_mulVec, val]; simpa [cl] using (Submodule.mem_iInf _).1 z i)
    exact ⟨x, by simp only [mulVecLin_apply, ← mulVec_mulVec, hs, map_add, bd, add_zero]⟩
  · let π := algebraMap R k
    refine (exists_minor ((mat M s * N * N').map π) fun v z => (kN'.map π).eq_zero ((kN.map π).eq_zero ?_)).imp fun a h =>
      IsUnit.of_map π _ ((π.map_det _).trans_ne h).isUnit
    refine mulVec_injective_iff_isUnit.2 ((mulVec_surjective_iff_isUnit.1 sur).map π.mapMatrix) ?_
    simp only [Matrix.map_mul, ← mulVec_mulVec] at z
    simp only [RingHom.mapMatrix_apply, fromRows_map, fromRows_mulVec, Matrix.map_mul, ← mulVec_mulVec, z, ((kN.map π).ker_iff _).2 ⟨_, rfl⟩, mulVec_zero, Sum.elim_zero_zero]
  · have : mat M (Point.rows Q ℓ c J) = fromRows (mat M c) ((mat M s).submatrix (sel J) id) := by
      ext (i | i); rfl
      by_cases h : i ∈ J <;> simp [mat, Point.rows, Charts.sel, s, h]
    refine (hu (mat M (Point.rows Q ℓ c J))).trans ?_
    rw [this, fromRows_mul, hu', ← mul_assoc]; rfl

end ArtinSoluble.L.LagrangianBundles.Tr.SelmerSummand
