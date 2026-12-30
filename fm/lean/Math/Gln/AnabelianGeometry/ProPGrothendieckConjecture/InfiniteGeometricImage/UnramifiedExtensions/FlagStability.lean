import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UnramifiedExtensions.Statements.Frames
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GraphsOfSurfaceGroups.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GraphsOfSurfaceGroups.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GraphsOfSurfaceGroups.MultiplierTheorem
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.GraphOfGroups

noncomputable section
namespace ProPGrothendieck.SO.SurfaceGraphMultiplier
open ProPGrothendieck.SO.M ProPGrothendieck.TowerLevels₃ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ MulAction
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup MarkedGroupWithDouble)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc ConjCyc)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (Cusp)
open ProPGrothendieck.SO.M ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.C ProPGrothendieck.SO.U Multiplicative MulAction
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
theorem exists_finite_conjCyc_orbit (lv : M.ExistsDeepLevels₂) (tb : M.TreeOfFamily) (ew : M.EdgeGroupNotDeep) (pj : M.LevelProjectionFormula) (kc : M.OrthogonalLinesFiniteClasses) : M.ForallMarkedCurves fun _ _ M => ∀ P : Subgroup (MulAut M.Q), MulAut.conj.range ≤ P → (∀ k ∈ P, ∃ v τ, M.RaisesMarksToPower k v τ) →
    (∀ N : OpenNormalSubgroup M.Q, ∃ l : SO.M.MarkedLevel M, l.O ≤ N ∧ MarkedSurfaceGroups.IsOpenCharacteristicSubgroup l.O.toSubgroup ∧ ∃ S, SO.M.IsInvariantOrthogonalFamily P l S) → ∃ y, IsOrthogonalToConjugatesLine M y ∧ ∃ T : Finset M.Q, ∀ k ∈ P, ∃ t ∈ T, ConjCyc t (k y) := by
  intro p _ M P hP by' hF
  classical
  obtain ⟨-, N0, hN0⟩ := lv p M
  obtain ⟨Nf, hNf⟩ := b0_fr M
  obtain ⟨l0, e0⟩ := hN0 (N0 ⊓ Nf) inf_le_left
  have fr := hNf l0.O.toSubgroup inferInstance (by rw [e0]; exact inf_le_right)
  obtain ⟨W, cW, hW⟩ := U.exists_layer_le_ker_of_exponent_class_two l0.Y
  have om := V.exponentPQuotientStatement_holds p l0.Y W hW
  have nW := C.normal_of_Cr cW
  have ck : ∀ k ∈ P, Continuous k := fun k hk => let ⟨_, _, b⟩ := by' k hk; b.1
  choose L h1 h2 S h3 using hF
  choose y y1 a a1 a2 using fun N => b0_pick tb ew hP l0 fr nW om (L N) (h3 N)
  have D : ∀ (l : SO.M.MarkedLevel M) N, N ≤ l.O → ∀ k ∈ P, ∀ k' ∈ P, ∀ n, OrthogonalOnLevel l ((k (y N).1) ^ n) ((k' (y N).1) ^ n) := fun l N le k hk k' hk' n =>
    b0_down pj hP ((h1 N).trans le) (fun k hk k' hk' m => b0_lev by' (h2 N) (h3 N) (a1 N) (a2 N) hk hk' m) hk hk' n
  have cB : IsClosed {z | ∃ h : z ∈ l0.O.toSubgroup, l0.q ⟨z, h⟩ ∉ W} := by
    have : {z | ∃ h : z ∈ l0.O.toSubgroup, l0.q ⟨z, h⟩ ∉ W}ᶜ = (l0.O.toSubgroup : Set M.Q)ᶜ ∪ Subtype.val '' (l0.q ⁻¹' (W : Set l0.Y.Q)) := Set.ext fun z => ⟨fun h => by
      by_cases m : z ∈ l0.O.toSubgroup
      · exact Or.inr ⟨⟨z, m⟩, by_contra fun w => h ⟨m, w⟩, rfl⟩
      · exact Or.inl m, by
      rintro (h | ⟨z, h, rfl⟩) ⟨m, w⟩
      · exact h m
      · exact w h⟩
    exact isOpen_compl_iff.1 (this ▸ l0.O.isClosed.isOpen_compl.union (l0.O.isOpen.isOpenMap_subtype_val _ (cW.1.preimage l0.con)))
  have : Nonempty (OpenNormalSubgroup M.Q) := ⟨N0⟩
  obtain ⟨y0, hy0⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (fun N : OpenNormalSubgroup M.Q => closure {z | ∃ N' ≤ N, z = (y N').1})
    (fun N N' => ⟨N ⊓ N', closure_mono fun _ ⟨K, le, e⟩ => ⟨K, le.trans inf_le_left, e⟩, closure_mono fun _ ⟨K, le, e⟩ => ⟨K, le.trans inf_le_right, e⟩⟩)
    (fun N => ⟨_, subset_closure ⟨N, le_rfl, rfl⟩⟩) (fun _ => isClosed_closure.isCompact) fun _ => isClosed_closure
  have icl : ∀ (C : Set M.Q) N, IsClosed C → (∀ N' ≤ N, (y N').1 ∈ C) → y0 ∈ C := fun C N cC h =>
    closure_minimal (by rintro _ ⟨N', le, rfl⟩; exact h N' le) cC (Set.mem_iInter.1 hy0 N)
  obtain ⟨m0, w0⟩ := icl _ N0 cB fun N' _ => ⟨(y N').2, y1 N'⟩
  have yO : ∀ l : SO.M.MarkedLevel M, ∀ k ∈ P, ∀ k' ∈ P, ∀ n, OrthogonalOnLevel l ((k y0) ^ n) ((k' y0) ^ n) := fun l k hk k' hk' n =>
    icl {z | OrthogonalOnLevel l ((k z) ^ n) ((k' z) ^ n)} l.O (b0_cl l ((ck k hk).pow n) ((ck k' hk').pow n)) fun N' le => D l N' le k hk k' hk' n
  have nc : y0 ∉ Cusp M.x := fun h => w0 (by rw [b0_ker l0 h m0]; exact W.one_mem)
  have y01 : y0 ≠ 1 := fun e => nc ⟨M.o, 1, by rw [e]; exact one_mem _⟩
  obtain ⟨yy, my, dy, uy⟩ := b0_root M y01
  obtain ⟨T0, hT0⟩ := kc p M {z | ∃ k ∈ P, z = k y0} (by
    rintro _ ⟨k, hk, rfl⟩ _ ⟨k', hk', rfl⟩ l g n
    have := yO l k hk (MulAut.conj g * k') (mul_mem (hP ⟨g, rfl⟩) hk') n
    simpa [conj_pow] using this)
  choose! ρ r1 r2 r3 using fun (d : M.Q) (h : d ≠ 1) => b0_root M h
  suffices H : ∀ k ∈ P, ∃ t ∈ T0.image ρ, ConjCyc t (k yy) by
    exact ⟨yy, ⟨my, fun ⟨c, t, h⟩ => nc ⟨c, t, b0_min h dy⟩, y0, dy, y01, fun l g n => by simpa [conj_pow] using yO l 1 (one_mem _) (MulAut.conj g) (hP ⟨g, rfl⟩) n⟩, _, H⟩
  intro k hk
  obtain ⟨t, tT, q, hq⟩ := hT0 _ ⟨k, hk, rfl⟩
  have t1 : t ≠ 1 := fun e => y01 (by
    have := b0_one (e ▸ hq)
    rw [conj_eq_one_iff] at this
    exact (map_eq_one_iff k k.injective).1 this)
  have cj : ∀ g : M.Q, Continuous (MulAut.conj g).toMonoidHom := fun g => show Continuous fun z => g * z * g⁻¹ by fun_prop
  refine ⟨ρ t, Finset.mem_image_of_mem _ tT, q⁻¹, ?_⟩
  have A : k y0 ∈ Cyc (q⁻¹ * ρ t * q⁻¹⁻¹) := by
    have := b0_map _ (cj q⁻¹) (b0_min (r2 t t1) hq)
    simpa [mul_assoc] using this
  have le1 : Cyc (q⁻¹ * ρ t * q⁻¹⁻¹) ≤ Cyc (k yy) := by
    have h0 : y0 ∈ Cyc (k⁻¹ (q⁻¹ * ρ t * q⁻¹⁻¹)) := by
      have := b0_map k⁻¹.toMonoidHom (ck _ (inv_mem hk)) A
      simpa using this
    have := b0_le k.toMonoidHom (ck k hk) (uy _ h0)
    simpa using this
  have le2 : Cyc (k yy) ≤ Cyc (q⁻¹ * ρ t * q⁻¹⁻¹) := by
    have h1 : Cyc (ρ t) ≤ Cyc (q * k yy * q⁻¹) := by
      have := b0_le _ (cj q) le1
      simpa [mul_assoc] using this
    have := b0_le _ (cj q⁻¹) ((r1 t t1).2 _ h1)
    simpa [mul_assoc] using this
  exact le_antisymm le2 le1
end ProPGrothendieck.SO.SurfaceGraphMultiplier
namespace ProPGrothendieck.SO.W
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Topology ProPGrothendieck.SO.M ProPGrothendieck.SO.SurfaceGraphMultiplier AbsoluteGrothendieck.ProcyclicUniformWeights
section
variable {p : ℕ} [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {κ : E →* MulAut Q} [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
open AbsoluteGrothendieck.MarkedGraphOfGroups in
theorem eventually_flag_stable_near_one (pr : ProP p Q) {k n} {G : CuspidalGraphOfGroups Q k n} (cD : ∀ v, IsClosed (G.D v : Set Q)) (c : Continuous fun z : E × Q => κ z.1 z.2) {u : E →* ℤ_[p]ˣ} (cu : Continuous u) (h : ∀ᶠ e in 𝓝 1, ∃ I, G.NatBy p G (κ e) (u e) I) :
    ∀ᶠ e in 𝓝 1, SurfaceGraphMultiplier.KeepsFlagsWithExponent (κ e) (u e) G := by
  have : Finite (G.Iso G) := .of_injective (fun I => (I.σ, I.τ)) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ e => by cases e; rfl
  choose _ ε ε1 ε2 _ using fun b => exists_padicPower pr (G.y b) 1
  have pw : ∀ b v w, MarkedGraphOfGroups.IsPadicPower₄ p (G.y b) v w ↔ ε b (.ofAdd v) = w := fun b v w => ⟨fun ⟨δ, d1, d2, d3⟩ => d3 ▸ SurfaceGraphMultiplier.as_all (P := fun z => ε b (.ofAdd z) = δ (.ofAdd z)) (isClosed_eq (ε1 b) d1) (by simp) (fun z o => by simp [ofAdd_add, o, ε2, d2]) v, fun o => ⟨_, ε1 b, ε2 b, o⟩⟩
  have k1 : ∀ d, Continuous (κ · d) := fun d => c.comp (.prodMk_left d)
  have cl : ∀ I, IsClosed {e | G.NatBy p G (κ e) (u e) I} := fun I => by
    convert isClosedMap_fst_of_compactSpace {z : E × (Fin (G.r + 1) → Q) × (MarkedGraphOfGroups.GraphFlag k n → Q) | (∀ v, (∀ d ∈ G.D v, (z.2.1 v)⁻¹ * κ z.1 d * z.2.1 v ∈ G.D (I.σ v)) ∧ ∀ d ∈ G.D (I.σ v), κ z.1⁻¹ (z.2.1 v * d * (z.2.1 v)⁻¹) ∈ G.D v) ∧
      ∀ b, z.2.2 b ∈ G.D (I.σ (G.vx b)) ∧ ε (I.τ b) (.ofAdd (u z.1)) = (z.2.1 (G.vx b) * z.2.2 b)⁻¹ * κ z.1 (G.y b) * (z.2.1 (G.vx b) * z.2.2 b)} (by
        simp only [Set.setOf_and, Set.setOf_forall]
        exact .inter (isClosed_iInter fun v => .inter (isClosed_biInter fun d _ => (cD _).preimage (by have := k1 d; fun_prop)) (isClosed_biInter fun d _ => (cD _).preimage (c.comp (f := fun z : E × (Fin (G.r + 1) → Q) × (MarkedGraphOfGroups.GraphFlag k n → Q) => (z.1⁻¹, z.2.1 v * d * (z.2.1 v)⁻¹)) (by fun_prop))))
          (isClosed_iInter fun b => .inter ((cD _).preimage (by fun_prop)) (isClosed_eq ((ε1 _).comp (continuous_ofAdd.comp (Units.continuous_val.comp (cu.comp continuous_fst)))) (by have := k1 (G.y b); fun_prop)))) using 1
    exact Set.ext fun e => ⟨fun ⟨f, a, b⟩ => let ⟨d, b⟩ := Classical.skolem.1 b; ⟨(e, f, d), ⟨fun v => ⟨fun d => (a v d).1, fun d m => (a v _).2 (by simpa [mul_assoc] using m)⟩, fun z => ⟨(b z).1, (pw ..).1 (b z).2⟩⟩, rfl⟩,
      by rintro ⟨⟨e, f, d⟩, ⟨a, b⟩, rfl⟩; exact ⟨f, fun v d => ⟨(a v).1 d, fun m => by simpa [mul_assoc] using (a v).2 _ m⟩, fun z => ⟨_, (b z).1, (pw ..).2 (b z).2⟩⟩⟩
  filter_upwards [h, eventually_all.2 fun I => show ∀ᶠ e in 𝓝 (1 : E), G.NatBy p G (κ e) (u e) I → G.NatBy p G (κ 1) (u 1) I from (em _).elim (fun o => .of_forall fun _ _ => o) fun o => mem_of_superset ((cl I).isOpen_compl.mem_nhds o) fun _ a b => (a b).elim] with e ⟨I, o⟩ w
  obtain ⟨f, a, b⟩ := w I o
  simp only [map_one, MulAut.one_apply, Units.val_one] at a b
  suffices ∀ m : ℕ, ∃ J : G.Iso G, J.τ = (I.τ ^ (m + 1) : Equiv.Perm _) ∧ G.NatBy p G (κ e) (u e) J from (this (Nat.card (Equiv.Perm (MarkedGraphOfGroups.GraphFlag k n)) - 1)).imp fun J h => ⟨h.1.trans (by
    rw [Nat.sub_add_cancel Nat.card_pos, pow_card_eq_one']; rfl), h.2⟩
  refine fun m => m.rec ⟨I, (pow_one (M := Equiv.Perm _) _).symm, o⟩ fun m ⟨J, e, f', a', b'⟩ => ⟨⟨J.σ.trans I.σ, J.τ.trans I.τ, fun b => (I.hvx _).trans (congrArg _ (J.hvx b)), fun b => (congrArg _ (J.hfl b)).trans (I.hfl _)⟩,
    by rw [pow_succ', ← e]; rfl, fun v => f' v * f (J.σ v), fun v d => (a' v d).trans ((a ..).trans (by simp [mul_assoc])), fun z => ?_⟩
  obtain ⟨d', m', w'⟩ := b' z
  obtain ⟨d, m, w⟩ := b (J.τ z)
  rw [J.hvx] at m w
  exact ⟨_, mul_mem ((a ..).1 m') m, by
    have := padicPower_conj (f (J.σ (G.vx z)) * d)⁻¹ w'
    rw [inv_inv] at this
    simpa [mul_assoc] using padicPower_trans w this⟩
end
open AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ ProPGrothendieck.SO.U in
theorem flag_stability_of_hypotheses (lv : M.ExistsDeepLevels₂) (tb : M.TreeOfFamily) (ew : M.EdgeGroupNotDeep) (pj : M.LevelProjectionFormula) (kc' : M.OrthogonalLinesFiniteClasses) (mg : SurfaceGraphMultiplier.CutAlongOneLine) : DeepFamiliesGiveCut := by
  intro p _ M E _ _ _ _ κ u cκ cu inn bY fa
  have kc : ∀ e, Continuous (κ e) := fun e => cκ.comp (.prodMk_right e)
  obtain ⟨y, sl, T, hT⟩ := exists_finite_conjCyc_orbit lv tb ew pj kc' p M _ inn (by rintro _ ⟨e, rfl⟩; exact ⟨_, bY e⟩) fa
  obtain ⟨H, c, h⟩ := mk_H cκ y (O := ⊤) isClosed_univ fun _ _ _ => trivial
  choose f f1 q f2 using fun e => hT _ ⟨e, rfl⟩
  have : Finite (E ⧸ H) := .of_injective (fun s => (⟨_, f1 s.out⟩ : T)) fun s s' w => by
    rw [← s.out_eq', ← s'.out_eq']
    have := mem_cyc_conj_iff₅.1 ((f2 s'.out).le (self_mem_cyc₆ _))
    rw [← show f s.out = f s'.out from congrArg Subtype.val w] at this
    exact QuotientGroup.eq.2 ((h _).2 ⟨κ s.out⁻¹ (q s'.out * (q s.out)⁻¹), trivial, by
      simpa [mul_assoc] using mk_mp (κ s.out⁻¹).toMonoidHom (kc _) (y := y) (by simpa using self_mem_cyc₆ y) ((f2 s.out).ge ((mem_cyc_conj_iff₅ (z := q s.out * ((q s'.out)⁻¹ * κ s'.out y * q s'.out) * (q s.out)⁻¹)).2 (by simpa [mul_assoc] using this)))⟩)
  have := H.finiteIndex_of_finite_quotient
  obtain ⟨G, gd, rg, cc⟩ := mg p M y sl
  refine ⟨G, gd, rg, fun ⟨d, t, o⟩ => cc.elim fun r w => sl.2.1 ⟨d, r⁻¹ * t, mem_cyc_conj_iff₅.2 (by simpa [mul_assoc] using mem_cyc_conj_iff₅.1 (b0_min o (w.ge (self_mem_cyc₆ _))))⟩,
    eventually_flag_stable_near_one M.pro (fun v => (gd.1.1 v).1) cκ cu (mem_of_superset ((H.isOpen_of_isClosed_of_finiteIndex c).mem_nhds H.one_mem) fun e m => ?_)⟩
  obtain ⟨r, -, o⟩ := (h e).1 m
  replace o : Cyc (κ e y) ≤ Cyc (r * y * r⁻¹) := b0_min (mem_cyc_conj_iff₅.2 o)
  replace o : ∀ i i', ConjCyc (G.c i) (κ e (G.c i')) := fun i i' => by
    rw [Subsingleton.elim i 0, Subsingleton.elim i' 0]; exact conjCyc_trans (conjCyc_symm₂ cc) (conjCyc_trans ⟨r, le_antisymm o ((as_max _ (kc e) sl.1).2 _ o)⟩ (conjCyc_map_of_continuous₃ (kc e) cc))
  obtain ⟨w, -, b⟩ := bY e
  obtain ⟨I, -, nb⟩ := graphOfGroupsFunctoriality_holds p M.Y.odd M.Q _ _ _ _ _ M.Q _ _ _ _ 1 1 G G (κ e) (u e) M.pro M.mk' M.mk' gd gd (kc e)
    (fun j => ⟨w j, M.u j, (M.lop j).1, (M.lop j).2, by rw [b j]; simp [mul_assoc]⟩) (fun i => ⟨i, o i i⟩) fun i => ⟨i, o i i⟩
  exact ⟨I, nb⟩
end ProPGrothendieck.SO.W
