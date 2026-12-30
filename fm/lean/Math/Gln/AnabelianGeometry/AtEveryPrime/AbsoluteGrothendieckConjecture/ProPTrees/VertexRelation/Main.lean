import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.OpenSubgroupType.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ConnectingMap.Conclusion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexRelation.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPTrees.TreeStatements


namespace AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProPTreeDecomposition MulAction

noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
open AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2 AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount AbsoluteGrothendieck.CuspedSurfaceGroupWeights.KX AbsoluteGrothendieck.ProPTreeDecomposition.ConnectingMap

def ScalesIntersectionFormBy {F : Type} [Group F] [TopologicalSpace F] {g : ℕ} (a b : Fin g → (⊤ : Subgroup F)) (φ : F ≃* F)
    (u : ℤ_[p]) : Prop := ∀ l l' : F → ℤ_[p], IsHom p ⊤ l → IsHom p ⊤ l' →
  om p a b (fun z : F => l (φ z)) (fun z : F => l' (φ z)) = u * om p a b l l'

def ConjugationPreservesIntersectionFormOfOpenNormal : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (g g' : ℕ) (A B : Fin g → (⊤ : Subgroup F)) (V : Subgroup F) [V.Normal] (a b : Fin g' → (⊤ : Subgroup V)) (q : F),
    ProP p F → SurfSys p ⊤ g A B → IsOpen (V : Set F) → SurfSys p ⊤ g' a b → ScalesIntersectionFormBy p a b (MulAut.conjNormal q) 1

def IntersectionSumVanishesOfTreeJumps : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (c : Fin k → F) (V : Type)
    [TopologicalSpace V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] [MulAction F V] [ContinuousSMul F V] (o t : procyclicCosetSpace c → V) (R : ℕ) (r : Fin R → V) ωs xs,
    ProP p F → SurfSys p ⊤ g a b → isProfiniteTreeModP p c V o t → Reps c o t r ωs xs → (∀ s, c s ≠ 1) →
    ∀ (m n : ℕ) (θ : Fin n → Fin k → ZMod (p ^ m)) (l d : Fin n → F → ZMod (p ^ m)) (f : Fin n → LocallyConstant V (ZMod (p ^ m))) (h : Fin R → F → ZMod (p ^ m)), Nonempty V → (∀ i, IsHomModPrimePow p m ⊤ (l i)) →
    (∀ i e, f i (t e) - f i (o e) = θ i e.1) → (∀ i w v, d i w = f i (w • v) - f i v) → (∀ ω, IsHomModPrimePow p m (stabilizer F (r ω)) (h ω)) → (∀ s, vertexFamilyJump c ωs xs h s = ∑ i, θ i s * l i (c s)) →
    ∑ i, ∑ j, (d i (a j) * l i (b j) - d i (b j) * l i (a j)) = 0

def JumpsApproximateUnitRelationSolutions : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (c : Fin k → F) (V : Type)
    [TopologicalSpace V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] [MulAction F V] [ContinuousSMul F V] (o t : procyclicCosetSpace c → V) (R : ℕ) (r : Fin R → V) ωs xs,
    ProP p F → SurfSys p ⊤ g a b → isProfiniteTreeModP p c V o t → Reps c o t r ωs xs → (∀ s, c s ≠ 1) → NoUnitVectorIsJump p c r ωs xs →
    ∀ ε : Fin k → ℤ_[p]ˣ, (∀ h : Fin R → F → ℤ_[p], (∀ ω, IsHom p (stabilizer F (r ω)) (h ω)) → ∑ s, (ε s : ℤ_[p]) * vertexFamilyJump c ωs xs h s = 0) → ∀ (z : Fin k → ℤ_[p]) (m : ℕ), ∑ s, (ε s : ℤ_[p]) * z s = 0 →
    ∃ h : Fin R → F → ℤ_[p], (∀ ω, IsHom p (stabilizer F (r ω)) (h ω)) ∧ ∀ s, (p : ℤ_[p]) ^ m ∣ vertexFamilyJump c ωs xs h s - z s
variable {p}

theorem exists_surface_system_scalesIntersectionFormBy_restrict {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (hP : ProP p F) {g : ℕ} {A B : Fin g → (⊤ : Subgroup F)}
    (hS : SurfSys p ⊤ g A B) (V : Subgroup F) (hV : IsOpen (V : Set F)) :
    ∃ (g' : ℕ) (a b : Fin g' → (⊤ : Subgroup V)), SurfSys p ⊤ g' a b ∧
      ∀ (φ : MulAut F) (u : ℤ_[p]) (ψ : MulAut V), Continuous φ → ScalesIntersectionFormBy p A B φ u →
        (∀ v : V, ((ψ v : V) : F) = φ v) → ScalesIntersectionFormBy p a b ψ u := by
  obtain ⟨g1, a, b, hS1, y, hy, hom⟩ :=
    h2_good_all p AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.IndexPInduction.openSubgroupIndexPInduction_holds (AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.surfaceIndexPStep_holds p) hP hS V hV
  refine ⟨g1, _, _, AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.BetaCaseModular.surf_top p V a b hS1, fun φ u ψ hc hO hψ l l' hl hl' => ?_⟩
  have hrel : (List.ofFn fun i => ψ (a i) * ψ (b i) * (ψ (a i))⁻¹ * (ψ (b i))⁻¹).prod = 1 := by
    have h0 := congrArg ψ hS1.2.1
    rw [map_list_prod, List.map_ofFn, map_one] at h0
    simpa [Function.comp_def] using h0
  obtain ⟨z, hz⟩ := surfaceForm_proportional p F V g1 g1 a b (fun i => ψ (a i)) (fun i => ψ (b i)) hS1 hrel
  obtain ⟨l0, m0, hl0, hm0, h1⟩ := h2_dual_pair p hS
  have e1 : om p a b (fun x => l0 (φ x)) (fun x => m0 (φ x)) = z * om p a b l0 m0 := by
    rw [← hz l0 m0 (h2_hom_restrict p hl0) (h2_hom_restrict p hm0)]
    simp only [om, hψ]
  rw [hom _ _ (h2_hom_comp p hc hl0) (h2_hom_comp p hc hm0), hO l0 m0 hl0 hm0, hom l0 m0 hl0 hm0, h1] at e1
  have hz0 : z = u := by
    apply mul_left_cancel₀ hy
    linear_combination -e1
  obtain ⟨L, hL, hLv⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupMarkedType.exists_isHom_extend_of_isHom_top p V l hl
  obtain ⟨L', hL', hLv'⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupMarkedType.exists_isHom_extend_of_isHom_top p V l' hl'
  have h := hz L L' hL hL'
  rw [hz0] at h
  unfold om at h ⊢
  simp only [hLv, hLv'] at h
  exact h

theorem conjugationPreservesIntersectionFormOfOpenNormal_holds : ConjugationPreservesIntersectionFormOfOpenNormal p := by
  intro F _ _ _ _ _ _ g g' A B V _ a b q hP hS hV hS' l l' hl hl'
  have := w_compact hV
  obtain ⟨g1, a1, b1, s1, h⟩ := exists_surface_system_scalesIntersectionFormBy_restrict hP hS V hV
  obtain ⟨ε, e⟩ := surfaceForm_eq_unit_mul_surfaceForm p a1 b1 a b s1 hS'
  have c : Continuous (MulAut.conjNormal q : MulAut V) := ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  have k : ∀ m : F → ℤ_[p], IsHom p ⊤ m → (fun z => m (MulAut.conj q z)) = m := fun m hm => funext fun z => by
    have u := hm.2 (q * z * q⁻¹) trivial q trivial
    rw [inv_mul_cancel_right, hm.2 q trivial z trivial] at u
    rw [MulAut.conj_apply]; linear_combination -u
  rw [e _ _ (h2_hom_comp p c hl) (h2_hom_comp p c hl'), e _ _ hl hl', h (MulAut.conj q) 1 _ ((continuous_const.mul continuous_id).mul continuous_const)
    (fun m m' hm hm' => by rw [k m hm, k m' hm', one_mul]) (fun _ => rfl) l l' hl hl']
  ring

theorem intersection_sum_eq_zero_of_heisenberg_cochain {F A : Type} [Group F] [CommRing A] {n g : ℕ} (d l : Fin n → F → A) (κ : F → A) (a b : Fin g → F) (hd : ∀ i x y, d i (x * y) = d i x + d i y)
    (h : ∀ x y, κ (x * y) = κ x + κ y + ∑ i, d i x * l i y) (r : κ (List.ofFn fun j => a j * b j * (a j)⁻¹ * (b j)⁻¹).prod = κ 1) :
    ∑ i, ∑ j, (d i (a j) * l i (b j) - d i (b j) * l i (a j)) = 0 := by
  have d1 : ∀ i, d i 1 = 0 := fun i => by simpa using hd i 1 1
  have k1 : κ 1 = 0 := by simpa [d1] using h 1 1
  have e : ∀ x y : F, x * y * x⁻¹ * y⁻¹ * (y * x) = x * y := fun x y => by group
  have dc : ∀ i x y, d i (x * y * x⁻¹ * y⁻¹) = 0 := fun i x y => by
    have := hd i (x * y * x⁻¹ * y⁻¹) (y * x)
    rw [e, hd i x y, hd i y x] at this
    linear_combination -this
  have kc : ∀ x y, κ (x * y * x⁻¹ * y⁻¹) = ∑ i, (d i x * l i y - d i y * l i x) := fun x y => by
    have := h (x * y * x⁻¹ * y⁻¹) (y * x)
    rw [e, h x y, h y x] at this
    simp only [dc, zero_mul, Finset.sum_const_zero] at this
    rw [Finset.sum_sub_distrib]
    linear_combination -this
  have kl : ∀ L : List F, (∀ x ∈ L, ∀ i, d i x = 0) → κ L.prod = (L.map κ).sum := fun L => by
    induction L with
    | nil => simp [k1]
    | cons x L ih =>
      intro m
      rw [List.prod_cons, h, ih fun y u => m y (List.mem_cons_of_mem _ u), List.map_cons, List.sum_cons]
      simp [m x List.mem_cons_self]
  have := kl _ fun x m i => by obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (show x ∈ List.ofFn fun j => a j * b j * (a j)⁻¹ * (b j)⁻¹ from m); exact dc i _ _
  rw [r, k1, List.map_ofFn, List.sum_ofFn] at this
  rw [Finset.sum_comm, this]
  exact Finset.sum_congr rfl fun j _ => (kc _ _).symm

theorem intersectionSumVanishesOfTreeJumps_holds : IntersectionSumVanishesOfTreeJumps p := by
  intro F _ _ _ _ _ _ g a b k c V _ _ _ _ _ _ o t R r ωs xs hP hS hT hR hc m n θ l d f h ⟨v0⟩ hl hf hd hh hj
  obtain ⟨hro, hr1, hxs⟩ := hR
  obtain ⟨hker, hsurj⟩ := AbsoluteGrothendieck.ProPTreeDecomposition.TreeExactModPrimePower.df_exact_main p F k c V o t hT m
  choose L hL using hsurj
  obtain ⟨-, -, heo, het, -, -, -⟩ := hT
  obtain ⟨Ψ, hΨ, ⟨U, hUo, hΨU⟩, hΨh⟩ := AbsoluteGrothendieck.ProPTreeDecomposition.TreeExactModPrimePower.df_glue_main F V R r hro hr1 (p ^ m) h hh
  obtain ⟨T, eT⟩ : ∃ T : Fin k → F → ZMod (p ^ m), ∀ s x, T s x = ∑ i, θ i s * l i x := ⟨_, fun _ _ => rfl⟩
  have Ta : ∀ s x y, T s (x * y) = T s x + T s y := fun s x y => by
    simp only [eT, fun i => (hl i).2 x trivial y trivial, mul_add, Finset.sum_add_distrib]
  have Tl : ∀ s, IsLocallyConstant (T s) := fun s => by
    rw [funext (eT s), IsLocallyConstant.iff_continuous]
    exact continuous_finsetSum _ fun i _ => continuous_const.mul ((hl i).1.continuous.comp (continuous_id.subtype_mk fun _ => trivial))
  obtain ⟨κ, -, hb⟩ := connectingMap_part1 c o t heo het L hL hker v0 T T (fun s x y _ => Ta s x y) Tl r ωs xs hxs h Ψ hΨ hUo hΨU hΨh (fun _ => 1) fun i => by
    have hst : ∀ (b : Bool) (z : F), z ∈ Cyc (c i) →
        (xs (i, b))⁻¹ * z * xs (i, b) ∈ stabilizer F (r (ωs (i, b))) := by
      intro b z hz
      rw [mem_stabilizer_iff, mul_smul, mul_smul, hxs]
      have hfix : z • baseEdgeEndpoint c o t (i, b) = baseEdgeEndpoint c o t (i, b) := by
        cases b
        · show z • o (baseEdge c i) = o (baseEdge c i)
          rw [← heo, smul_baseEdge_of_mem_cyc c i z hz]
        · exact smul_terminal_eq_of_mem_cyc c t het i z hz
      rw [hfix, ← hxs, inv_smul_smul]
    have hlc : ∀ b : Bool, IsLocallyConstant fun z : Cyc (c i) =>
        h (ωs (i, b)) ((xs (i, b))⁻¹ * z * xs (i, b)) := by
      intro b
      let φ : Cyc (c i) → stabilizer F (r (ωs (i, b))) := fun z => ⟨_, hst b z z.2⟩
      have hφ : Continuous φ := Continuous.subtype_mk
        ((continuous_const.mul continuous_subtype_val).mul continuous_const) _
      exact ((hh _).1).comp_continuous hφ
    have hadd : ∀ b : Bool, ∀ x ∈ Cyc (c i), ∀ y ∈ Cyc (c i),
        h (ωs (i, b)) ((xs (i, b))⁻¹ * (x * y) * xs (i, b)) =
          h (ωs (i, b)) ((xs (i, b))⁻¹ * x * xs (i, b)) + h (ωs (i, b)) ((xs (i, b))⁻¹ * y * xs (i, b)) := by
      intro b x hx y hy
      have e : (xs (i, b))⁻¹ * (x * y) * xs (i, b) =
          ((xs (i, b))⁻¹ * x * xs (i, b)) * ((xs (i, b))⁻¹ * y * xs (i, b)) := by group
      rw [e, (hh _).2 _ (hst b x hx) _ (hst b y hy)]
    simp only [one_mul]
    refine additive_eqOn_cyc_of_apply_eq (c i) _ _ ((hlc true).sub (hlc false)) ((Tl i).comp_continuous continuous_subtype_val) (fun x hx y hy => ?_) (fun x _ y _ => Ta i x y) ((hj i).trans (eT _ _).symm)
    rw [hadd true x hx y hy, hadd false x hx y hy]; ring
  have ps : ∀ y v, normalisedLift L v0 (edgeCocycle c T T (fun s x y _ => Ta s x y) Tl fun _ => 1) y v = ∑ i, l i y * (f i v - f i v0) := fun y v => by
    have lc : IsLocallyConstant fun v => ∑ i, l i y * (f i v - f i v0) := (IsLocallyConstant.iff_continuous _).2
      (continuous_finsetSum _ fun i _ => continuous_const.mul ((f i).continuous.sub continuous_const))
    refine sub_eq_zero.1 (eq_zero_of_jumps_eq_zero_of_apply_eq_zero v0 hker (normalisedLift L v0 (edgeCocycle c T T (fun s x y _ => Ta s x y) Tl fun _ => 1) y - ⟨_, lc⟩) (fun e => ?_) ?_ v)
    · have u := psi_jump L v0 hL (edgeCocycle c T T (fun s x y _ => Ta s x y) Tl fun _ => 1) y e
      have w : ∑ i, l i y * (f i (t e) - f i v0) - ∑ i, l i y * (f i (o e) - f i v0) = T e.1 y := by
        rw [eT, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [← hf i e]; ring
      obtain ⟨i, x, rfl⟩ := exists_edge_eq_mk c e
      replace u : _ = 1 * (T i x - T i (y⁻¹ * x)) := u
      have z := Ta i y (y⁻¹ * x)
      rw [mul_inv_cancel_left] at z
      show (_ - ∑ i : Fin n, l i y * (f i _ - f i v0)) - (_ - ∑ i : Fin n, l i y * (f i _ - f i v0)) = 0
      linear_combination u - w + z
    · show _ - ∑ i, l i y * (f i v0 - f i v0) = 0
      simp [psi_v0]
  refine intersection_sum_eq_zero_of_heisenberg_cochain d l κ _ _ (fun i x y => by rw [hd i (x * y) v0, hd i x (y • v0), hd i y v0, mul_smul]; ring) (fun x y => ?_) (congrArg κ (coe_prod_commutators_eq_one a b hS.2.1))
  have u := hb x y
  rw [cocycleDefect, psi_v0, psi_v0, ps] at u
  have w : ∑ i, l i y * (f i (x⁻¹ • v0) - f i v0) = -∑ i, d i x * l i y := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hd i x (x⁻¹ • v0), smul_inv_smul]; ring
  linear_combination u - w

theorem jumpsApproximateUnitRelationSolutions_holds : JumpsApproximateUnitRelationSolutions p := by
  classical
  intro F _ _ _ _ _ _ g a b k c V _ _ _ _ _ _ o t R r ωs xs hP hS hT hR hc hN ε hε z m
  obtain ⟨u, -, h2⟩ := connectingMapJumps_holds₂ p F g a b k c V o t hP hS hT R r ωs xs hR hc 1 le_rfl
  have lf : ∀ θ : Fin k → ZMod p, ∑ s, ((u s).val : ZMod p) * θ s = 0 → ∃ l : Fin R → F → ℤ_[p], (∀ ω, IsHom p (stabilizer F (r ω)) (l ω)) ∧ ∀ s, PadicInt.toZMod (vertexFamilyJump c ωs xs l s) = θ s := fun θ e => by
    obtain ⟨h, hh, hj⟩ := h2 θ e
    choose l hl hlr using fun ω => AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelationFromLevel.modPHomLiftsToPadicInt_holds p F g a b hP hS (stabilizer F (r ω)) (isClosed_vertex_stabilizer _) (h ω) (hh ω)
    refine ⟨l, hl, fun i => ?_⟩
    rw [← hj i, vertexFamilyJump, map_sub, hlr _ _ (flag_conj_mem_stabilizer p hT hR (i, true)), hlr _ _ (flag_conj_mem_stabilizer p hT hR (i, false))]
  obtain ⟨w, lf⟩ : ∃ w : Fin k → ZMod p, ∀ θ : Fin k → ZMod p, ∑ s, w s * θ s = 0 → ∃ l : Fin R → F → ℤ_[p], (∀ ω, IsHom p (stabilizer F (r ω)) (l ω)) ∧ ∀ s, PadicInt.toZMod (vertexFamilyJump c ωs xs l s) = θ s := ⟨_, lf⟩
  have pr : ∀ s s', PadicInt.toZMod (ε s : ℤ_[p]) * w s' = PadicInt.toZMod (ε s' : ℤ_[p]) * w s := fun s s' => by
    obtain ⟨l, hl, e⟩ := lf (fun i => (if i = s then w s' else 0) - (if i = s' then w s else 0)) (by simp [mul_sub, Finset.sum_sub_distrib, mul_comm])
    have e2 := congrArg PadicInt.toZMod (hε l hl)
    simp only [map_sum, map_zero, map_mul, e, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at e2
    exact sub_eq_zero.1 e2
  induction m generalizing z with
  | zero => exact fun _ => ⟨fun _ _ => 0, fun _ => ⟨continuousOn_const, by simp⟩, by simp⟩
  | succ m ih =>
    intro hz
    obtain ⟨l, hl, e⟩ := lf (fun s => PadicInt.toZMod (z s)) (by
      rcases isEmpty_or_nonempty (Fin k) with n | ⟨⟨s0⟩⟩
      · simp
      refine (mul_eq_zero.1 ?_).resolve_left ((ε s0).isUnit.map PadicInt.toZMod).ne_zero
      have e2 := congrArg (fun x => w s0 * PadicInt.toZMod x) hz
      simp only [map_sum, map_zero, map_mul, mul_zero, Finset.mul_sum] at e2
      rw [← e2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by linear_combination PadicInt.toZMod (z s) * pr s0 s)
    choose y hy using fun s => show (p : ℤ_[p]) ∣ z s - vertexFamilyJump c ωs xs l s by
      rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, e, sub_self]
    obtain ⟨l', hl', e'⟩ := ih y (by
      refine (mul_eq_zero.1 ?_).resolve_left (padicInt_natCast_prime_ne_zero p)
      rw [Finset.mul_sum, ← sub_self (0 : ℤ_[p])]
      nth_rewrite 1 [← hz]
      rw [← hε l hl, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by linear_combination -(ε s : ℤ_[p]) * hy s)
    refine ⟨fun ω x => l ω x + p * l' ω x, fun ω => ⟨(hl ω).1.add (continuousOn_const.mul (hl' ω).1), fun x u y v => by simp only [(hl ω).2 x u y v, (hl' ω).2 x u y v]; ring⟩, fun s => ?_⟩
    obtain ⟨q, hq⟩ := e' s
    have := hy s
    refine ⟨q, ?_⟩
    simp only [vertexFamilyJump] at *
    linear_combination p * hq - this

theorem isHomModPrimePow_ext_on_surface_generators {F : Type} [Group F] [TopologicalSpace F] {g m : ℕ} {a b : Fin g → (⊤ : Subgroup F)} (hS : SurfSys p ⊤ g a b) {d d' : F → ZMod (p ^ m)} (h : IsHomModPrimePow p m ⊤ d) (h' : IsHomModPrimePow p m ⊤ d')
    (e : ∀ i, d (Sum.elim a b i : (⊤ : Subgroup F)) = d' (Sum.elim a b i : (⊤ : Subgroup F))) (x : F) : d x = d' x :=
  DFunLike.congr_fun (MM.zmodHom_ext_of_isAbelianPPowerBasis p (MM.gen_of_surf p hS) (t := MonoidHom.mk' (fun x => Multiplicative.ofAdd (d x)) fun x y => h.2 x trivial y trivial)
    (t' := MonoidHom.mk' (fun x => Multiplicative.ofAdd (d' x)) fun x y => h'.2 x trivial y trivial) h.1 h'.1 e) ⟨x, trivial⟩

theorem re_key_atEveryPrime {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} {k : ℕ} {c : Fin k → F}
    {V : Type} [TopologicalSpace V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] [MulAction F V] [ContinuousSMul F V] {o t : procyclicCosetSpace c → V} {R : ℕ} {r : Fin R → V} {ωs xs}
    (hU : CrossingHomNeZero p) (hP : ProP p F) (hS : SurfSys p ⊤ g a b) (hT : isProfiniteTreeModP p c V o t) (hR : Reps c o t r ωs xs) (hM : ∀ s, MaxCyc (c s)) (hN : NoPartIsCoboundary p c o t) (hprim : ∀ s, ∃ l ∈ locallyConstantHomsZMod p F, l (c s) ≠ 0)
    (ε : Fin k → ℤ_[p]ˣ) (hε : ∀ h : Fin R → F → ℤ_[p], (∀ ω, IsHom p (stabilizer F (r ω)) (h ω)) → ∑ s, (ε s : ℤ_[p]) * vertexFamilyJump c ωs xs h s = 0)
    (φ : MulAut F) (cφ : Continuous φ) (oφ : ScalesIntersectionFormBy p a b φ 1) (s : C(V, V)) (τ : procyclicCosetSpace c → procyclicCosetSpace c) (s1 : ∀ x v, s (x • v) = φ x • s v) (so : ∀ e, s (o e) = o (τ e)) (st : ∀ e, s (t e) = t (τ e))
    {j j' : Fin k} (jj : ∀ e, (τ e).1 = j ↔ e.1 = j') (u u' : ℤ_[p]) (hu : ∀ l, IsHom p ⊤ l → ε j * (u' * l (c j)) = ε j' * (u * l (φ (c j')))) : u = u' := by
  classical
  refine PadicInt.ext_of_toZModPow.1 fun m0 => ?_
  suffices k : PadicInt.toZModPow (m0 + 1) u = PadicInt.toZModPow (m0 + 1) u' by
    rw [← PadicInt.zmod_cast_comp_toZModPow m0 (m0 + 1) m0.le_succ, RingHom.comp_apply, RingHom.comp_apply, k]
  obtain ⟨π, hπ⟩ : ∃ π, π = PadicInt.toZModPow (p := p) (m0 + 1) := ⟨_, rfl⟩
  obtain ⟨hker, hsurj⟩ := AbsoluteGrothendieck.ProPTreeDecomposition.TreeExactModPrimePower.df_exact_main p F k c V o t hT (m0 + 1)
  obtain ⟨f, hf⟩ := hsurj ⟨fun e => if e.1 = j then 1 else 0, isLocallyConstant_edge_of_forall c _ fun i => IsLocallyConstant.const (if i = j then (1 : ZMod (p ^ (m0 + 1))) else 0)⟩
  replace hf : ∀ e, f (t e) - f (o e) = if e.1 = j then 1 else 0 := hf
  let v0 := o (baseEdge c j)
  obtain ⟨d, hd⟩ : ∃ d : F → ZMod (p ^ (m0 + 1)), ∀ w v, d w = f (w • v) - f v := by
    choose d hd using fun w : F => hker (f.comap ⟨fun v => w • v, continuous_const_smul w⟩ - f) fun e => by
      have := hf (w • e)
      rw [hT.2.2.1, hT.2.2.2.1, show (w • e).1 = e.1 from rfl, ← hf e] at this
      show f (w • t e) - f (t e) = f (w • o e) - f (o e)
      linear_combination this
    exact ⟨d, fun w v => (hd w v).symm⟩
  have dH : IsHomModPrimePow p (m0 + 1) ⊤ d := ⟨by
    simp only [fun w => hd w v0]
    exact (f.isLocallyConstant.comp_continuous (continuous_subtype_val.smul continuous_const)).sub (IsLocallyConstant.const _), fun x _ y _ => by rw [hd (x * y) v0, hd x (y • v0), hd y v0, mul_smul]; ring⟩
  obtain ⟨D, hD, eD⟩ := MM.exists_isHom_of_isAbelianPPowerBasis p (MM.gen_of_surf p hS) fun i => ((d (Sum.elim a b i : (⊤ : Subgroup F))).val : ℤ_[p])
  have Dd : ∀ x, π (D x) = d x := hπ ▸ isHomModPrimePow_ext_on_surface_generators hS (isHomModPrimePow_toZModPow p _ _ D hD) dH fun i => by rw [eD, map_natCast, ZMod.natCast_zmod_val]
  have key : ∀ l, IsHom p ⊤ l → (π u' - π u) * π (om p a b D l) = 0 := fun l hl => by
    obtain ⟨h, hh, e⟩ := jumpsApproximateUnitRelationSolutions_holds F g a b k c V o t R r ωs xs hP hS hT hR (fun s => (hM s).1) (noUnitVectorIsJump_of_noPartIsCoboundary p hU hP hS hT hM hN hprim hR) ε hε
      (fun i => (if i = j then u' * l (c i) else 0) - if i = j' then u * l (φ (c i)) else 0) (m0 + 1) (by simp [mul_sub, Finset.sum_sub_distrib, hu l hl])
    have x := intersectionSumVanishesOfTreeJumps_holds F g a b k c V o t R r ωs xs hP hS hT hR (fun s => (hM s).1) (m0 + 1) 2 ![fun i => π u' * if i = j then 1 else 0, fun i => -π u * if i = j' then 1 else 0]
      ![fun x => π (l x), fun x => π (l (φ x))] ![fun x => π u' * d x, fun x => -π u * d (φ x)] ![f.map (π u' * ·), (f.comap s).map (-π u * ·)] (fun ω x => π (h ω x)) ⟨v0⟩
      (Fin.forall_fin_two.2 ⟨hπ ▸ isHomModPrimePow_toZModPow p _ _ l hl, hπ ▸ isHomModPrimePow_toZModPow p _ _ _ (h2_hom_comp p cφ hl)⟩)
      (Fin.forall_fin_two.2 ⟨fun e => (mul_sub _ _ _).symm.trans (congrArg _ (hf e)), fun e => (mul_sub _ _ _).symm.trans (congrArg _ (by
        show f (s (t e)) - f (s (o e)) = _
        rw [so, st, hf]; exact if_congr (jj e) rfl rfl))⟩)
      (Fin.forall_fin_two.2 ⟨fun w v => (congrArg _ (hd w v)).trans (mul_sub _ _ _), fun w v => by
        show -π u * d (φ w) = -π u * f (s (w • v)) - -π u * f (s v)
        rw [s1, hd (φ w) (s v), mul_sub]⟩)
      (fun ω => hπ ▸ isHomModPrimePow_toZModPow p _ _ _ (hh ω)) fun i => by
        have := e i
        rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, ← hπ, map_sub, sub_eq_zero, vertexFamilyJump, map_sub] at this
        refine this.trans ?_
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_sub]
        split_ifs <;> simp [sub_eq_add_neg]
    have y := congrArg π (oφ D l hD hl)
    rw [one_mul] at y
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_assoc, ← mul_sub, ← Finset.mul_sum] at x
    simp only [om, map_sum, map_sub, map_mul, Dd] at y ⊢
    rw [y] at x
    linear_combination x
  let ρ := ZMod.castHom (dvd_pow_self p m0.succ_ne_zero) (ZMod p)
  obtain ⟨z, v, hz⟩ := hU F g a b k c V o t hP hS hT hM hN j (hprim j) (f.map ρ) fun e => by
    show ρ (f (t e)) - ρ (f (o e)) = if e.1 = j then 1 else 0
    rw [← map_sub, hf]; split_ifs <;> simp
  have kd : ∀ x, (π u' - π u) * d x = 0 := isHomModPrimePow_ext_on_surface_generators hS (d := fun x => (π u' - π u) * d x) (d' := fun _ => 0) ⟨dH.1.comp _, fun x _ y _ => by simp only [dH.2 x trivial y trivial, mul_add]⟩
    ⟨IsLocallyConstant.const _, by simp⟩ fun i => by
      obtain ⟨l, hl, el⟩ := MM.exists_isHom_of_isAbelianPPowerBasis p (MM.gen_of_surf p hS) fun i' => if i' = i.swap then (1 : ℤ_[p]) else 0
      have := key l hl
      have e1 : ∀ n, l (a n) = _ := fun n => el (.inl n)
      have e2 : ∀ n, l (b n) = _ := fun n => el (.inr n)
      rcases i with i | i <;> simpa [om, e1, e2, Dd] using this
  have un : IsUnit (d z) := by
    rw [← ZMod.natCast_zmod_val (d z), ZMod.isUnit_iff_coprime]
    refine Nat.Coprime.pow_right _ (((Fact.out : p.Prime).coprime_iff_not_dvd.2 fun n => hz (sub_eq_zero.1 ?_)).symm)
    show ρ (f (z • v)) - ρ (f v) = 0
    rw [← map_sub, ← hd, ← ZMod.natCast_zmod_val (d z), map_natCast, (ZMod.natCast_eq_zero_iff _ _).2 n]
  rw [← hπ]
  exact (sub_eq_zero.1 (un.mul_left_eq_zero.1 (kd z))).symm

end

theorem vertexRelation_of_existsRepresentatives_atEveryPrime (hD : ConnectingMapJumps p) (hU : CrossingHomNeZero p) (hPr : PrimitivityStatement p) (hL : TreeForOpenNormalSubgroup p)
    (hR : ExistsRepresentatives p) : VertexEdgeRelationWithUnitsAtEveryPrime p := by
  classical
  have hL0 := hL
  intro hp F _ _ _ _ _ _ g a b k c V _ _ _ _ _ _ o t hP hS hT hM hRed hN R r ωs xs hRp
  obtain ⟨W, hWn, hWo, hprim⟩ := hPr F g a b k c hP hS (fun s => (hM s).1)
  haveI := hWn
  obtain ⟨k', y, η, hη, hy, hTW, hNW⟩ := hL0 F g a b k c V o t hP hS hT hM hRed hN W hWn hWo
  have hLift := AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelationFromLevel.modPHomLiftsToPadicInt_holds p
  have hLev := jumpRelationUnitCoeffsUnique_of_connectingMapJumps p hD hU hLift
  have hCW := AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelationFromLevel.procyclicInterSubgroup_holds
  have hexistsReps := hR
  haveI := w_compact hWo
  haveI := w_csmul W V
  obtain ⟨g', a', b', hS'⟩ := w_surf p hP hS hWo
  obtain ⟨R', r', ωs', xs', hR'⟩ := hexistsReps W k' y V (o ∘ η) (t ∘ η) hTW
  have hprimW : ∀ j, ∃ l ∈ locallyConstantHomsZMod p W, l (y j) ≠ 0 := fun j => by
    obtain ⟨l, hl, hly⟩ := hprim _ _ (hy j).2
    exact ⟨fun x => l x, ⟨hl.1, fun x y => hl.2 x x.2 y y.2⟩, hly⟩
  obtain ⟨ε', hrel, huniq⟩ := hLev W g' a' b' k' y V (o ∘ η) (t ∘ η) (w_proP p hP W) hS' hTW
    (fun j => (hy j).1) hNW hprimW R' r' ωs' xs' hR'
  have hwex : ∀ j, ∃ w : ℤ_[p]ˣ, ∀ (H' : Subgroup F) (l : F → ℤ_[p]),
      Cyc (canonicalEdgeGenerator W c (η (baseEdge y j))) ≤ H' → IsHom p H' l →
        l (y j) = w * l (canonicalEdgeGenerator W c (η (baseEdge y j))) := by
    intro j
    have hg4 := cyc_eq_cyc_canonicalEdgeGenerator hCW hWo y η hη j
    obtain ⟨t0, ht0⟩ := (hy j).2
    have hlift : IsLift W (c (η (baseEdge y j)).1) (canonicalEdgeGenerator W c (η (baseEdge y j))) := ⟨t0, hg4 ▸ ht0⟩
    obtain ⟨l, hl, hlγ⟩ := hprim _ _ hlift
    obtain ⟨l0, hl0, hl0r⟩ := hLift F g a b hP hS W (Subgroup.isClosed_of_isOpen W hWo) l hl
    have hγW := canonicalEdgeGenerator_mem (W := W) (c := c) (η (baseEdge y j))
    have hu : IsUnit (l0 (canonicalEdgeGenerator W c (η (baseEdge y j)))) :=
      isUnit_of_toZMod_ne_zero p _ (by rw [hl0r _ hγW]; exact hlγ)
    exact exists_unit_hom_eq_mul_of_cyc_eq p hl0 hg4 (Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le).2 hγW)
      (Subgroup.isClosed_of_isOpen W hWo)) hu
  choose w hw using hwex
  have hJ : ∀ H, IsEquivariantVertexHomSystem p W H → ∀ j, vertexFamilyJump y ωs' xs' (fun ω (x : W) => H (r' ω) x) j =
      w j * systemJump p W c o t H (η (baseEdge y j)) := fun H hH j =>
    jump_sys p hWo hT y η hη hTW hR' hH j (w j) (hw j)
  refine AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelationFromLevel.jumpRelationFromFiniteLevel_holds p F k c V o t hP hT W hWo k' y η hη (fun j => ε' j * w j) (fun H hH => ?_) (fun j j' h => ?_) R r ωs xs hRp
  · have e := hrel (fun ω (x : W) => H (r' ω) x) (fun ω => sys_fam p hH (r' ω))
    rw [← e]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hJ H hH j]
    push_cast
    ring
  obtain ⟨σ, hσ⟩ := exists_translate_edge_of_fst_eq _ _ h.symm
  have cj : ∀ (q : F) (x : W) (e : procyclicCosetSpace c), (η.symm (q • (x : F) • e)).1 = (η.symm (q • e)).1 := fun q x e => by
    rw [← symm_smul_fst_eq hη (MulAut.conjNormal q x) (q • e), ← mul_smul, ← mul_smul, MulAut.conjNormal_apply, inv_mul_cancel_right]
  have cW : ∀ e, Cyc (canonicalEdgeGenerator W c e) ≤ W := fun e => Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (canonicalEdgeGenerator_mem e)) (Subgroup.isClosed_of_isOpen W hWo)
  refine Units.ext (re_key_atEveryPrime hU (w_proP p hP W) hS' hTW hR' (fun j => (hy j).1) hNW hprimW ε' hrel (MulAut.conjNormal σ) (((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _)
    (conjugationPreservesIntersectionFormOfOpenNormal_holds F g g' a b W a' b' σ hP hS hWo hS') ⟨fun v => σ • v, continuous_const_smul σ⟩ (fun e => η.symm (σ • η e)) (fun x v => ?_) (fun e => ?_) (fun e => ?_) (j := j) (j' := j') (fun e => ⟨fun q => ?_, fun q => ?_⟩) _ _ fun l hl => ?_)
  · show σ • (x : F) • v = (σ * x * σ⁻¹) • σ • v
    rw [← mul_smul, ← mul_smul, inv_mul_cancel_right]
  · show σ • o (η e) = o (η (η.symm _))
    rw [η.apply_symm_apply, hT.2.2.1]
  · show σ • t (η e) = t (η (η.symm _))
    rw [η.apply_symm_apply, hT.2.2.2.1]
  · obtain ⟨x, hx⟩ := exists_smul_baseEdge_eq₂ hη (σ • η e)
    have := cj σ⁻¹ x (η (baseEdge y j))
    rwa [← show (η.symm (σ • η e)).1 = j from q, hx, inv_smul_smul, η.symm_apply_apply, show (η.symm (σ • η e)).1 = j from q, ← hσ, inv_smul_smul, symm_apply_baseEdge_fst] at this
  · obtain ⟨x, hx⟩ := exists_smul_baseEdge_eq₂ hη (η e)
    rw [η.symm_apply_apply, q] at hx
    show (η.symm (σ • η e)).1 = j
    rw [← hx, cj, hσ, symm_apply_baseEdge_fst]
  obtain ⟨L, hL, eL⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupMarkedType.exists_isHom_extend_of_isHom_top p W l hl
  have h1 := hw j W L (cW _) hL
  have h2 := hw j' W (fun x => L (σ * x * σ⁻¹)) (cW _) ⟨hL.1.comp ((continuous_const.mul continuous_id).mul continuous_const).continuousOn fun x m => hWn.conj_mem x m σ, fun x m z n => by
    beta_reduce; rw [← hL.2 _ (hWn.conj_mem x m σ) _ (hWn.conj_mem z n σ)]; congr 1; group⟩
  beta_reduce at h2
  rw [← canonicalEdgeGenerator_smul, hσ] at h2
  rw [← eL, ← eL, h1, MulAut.conjNormal_apply, h2]
  push_cast
  ring

end

end AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
