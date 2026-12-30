import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.DeepNormalSubgroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.MarkedCurveFamilies.PullbackOpenSubgroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.DoubleEquations.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.ClassStabilizer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.CentralExtension

noncomputable section
namespace ProPGrothendieck.SO.M
open ProPGrothendieck.TowerLevels₃ (ProPLevel)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup MarkedGroupWithDouble)
open ProPGrothendieck.SO.U (PairingVanishesOn Og)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc ConjCyc)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (Cusp)
open MulAction
variable {p : ℕ} [Fact p.Prime] {M : MarkedGroupWithDouble p} {P : Subgroup (MulAut M.Q)}
theorem b0_ker (l : MarkedLevel M) {z : M.Q} (h : z ∈ Cusp M.x) (m : z ∈ l.O.toSubgroup) : l.q ⟨z, m⟩ = 1 := by
  obtain ⟨c, t, h⟩ := h
  have : (⟨z, m⟩ : l.O.toSubgroup) ∈ l.q.ker := by
    rw [l.ker]
    exact Subgroup.mem_sInf.2 fun U hU => hU.2.2.2 ⟨_, Or.inr ⟨c, t, rfl⟩, h⟩
  exact this
theorem b0_lev (by' : ∀ k ∈ P, ∃ v τ, M.RaisesMarksToPower k v τ) {l : MarkedLevel M} (cr : IsOpenCharacteristicSubgroup l.O.toSubgroup) {S : Set l.Y.Q} (fa : IsInvariantOrthogonalFamily P l S) {a : l.Y.Q} (ha : a ∈ S) {y : M.Q}
    (cm : ∀ (u : l.O.toSubgroup) (m : ℕ), u.1 = y ^ m → Commute (l.q u) a) {k k' : MulAut M.Q} (hk : k ∈ P) (hk' : k' ∈ P) (m : ℕ) : OrthogonalOnLevel l ((k y) ^ m) ((k' y) ^ m) := by
  obtain ⟨I, hI⟩ := U.exists_isIntersectionPairingFamily C.intersection_numbers_exist l.Y
  obtain ⟨α, rfl⟩ := l.sur a
  have key : ∀ k ∈ P, ∀ u : l.O.toSubgroup, u.1 = (k y) ^ m → ∃ a' ∈ S, Commute (l.q u) a' := fun k hk u hu => by
    obtain ⟨v, τ, b⟩ := by' k hk
    obtain ⟨v', τ', b'⟩ := by' k⁻¹ (inv_mem hk)
    have o : ∀ x, x ∈ l.O.toSubgroup ↔ k x ∈ l.O.toSubgroup := fun x => ⟨cr.2 k b.1 x, fun h => by simpa using cr.2 k⁻¹ b'.1 _ h⟩
    obtain ⟨c₁, -, hc⟩ := MarkedSurfaceGroups.exists_induced_mulAut_on_level l MarkedSurfaceGroups.proTwoSectionsEllipticCurve_holds₄ b o
    have mw : y ^ m ∈ l.O.toSubgroup := (o _).2 (by rw [map_pow, ← hu]; exact u.2)
    have e1 : l.q u = c₁ (l.q ⟨y ^ m, mw⟩) := hc ⟨y ^ m, mw⟩ u (hu.trans (map_pow k y m).symm)
    have e2 : l.q ⟨k α, (o _).1 α.2⟩ = c₁ (l.q α) := hc α _ rfl
    exact ⟨c₁ (l.q α), e2 ▸ fa.2.2.2 k hk α _ rfl ha, e1 ▸ (cm _ m rfl).map c₁⟩
  intro u v hu hv
  obtain ⟨a1, s1, c1⟩ := key k hk u hu
  obtain ⟨a2, s2, c2⟩ := key k' hk' v hv
  exact orthogonal_of_commute_orthogonal hI (fa.2.2.1 a1 s1 a2 s2) (fun e => fa.2.1 (e ▸ s1)) (fun e => fa.2.1 (e ▸ s2)) c1 c2
theorem b0_down (pj : LevelProjectionFormula) (hP : MulAut.conj.range ≤ P) {l l' : MarkedLevel M} (le : l'.O ≤ l.O) {y : M.Q} (h : ∀ k ∈ P, ∀ k' ∈ P, ∀ m, OrthogonalOnLevel l' ((k y) ^ m) ((k' y) ^ m))
    {k k' : MulAut M.Q} (hk : k ∈ P) (hk' : k' ∈ P) (n : ℕ) : OrthogonalOnLevel l ((k y) ^ n) ((k' y) ^ n) := by
  obtain ⟨I, hI⟩ := U.exists_isIntersectionPairingFamily C.intersection_numbers_exist l.Y
  intro u v hu hv
  have := l'.O.toSubgroup.quotient_finite_of_isOpen l'.O.isOpen
  have d0 : (l'.O.toSubgroup.index : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 Subgroup.index_ne_zero_of_finite
  have pw := l'.O.toSubgroup.pow_index_mem
  have := pj p M l l' le ((k y) ^ (n * l'.O.toSubgroup.index)) (by rw [pow_mul]; exact pw _) ((k' y) ^ (n * l'.O.toSubgroup.index)) (by rw [pow_mul]; exact pw _) (fun g _ => by
    have := h k hk (MulAut.conj g * k') (mul_mem (hP ⟨g, rfl⟩) hk') (n * l'.O.toSubgroup.index)
    simpa [conj_pow] using this) (u ^ l'.O.toSubgroup.index) (v ^ l'.O.toSubgroup.index) (by simp [hu, pow_mul]) (by simp [hv, pow_mul])
  rw [map_pow, map_pow, U.pairing_zero_iff hI isOpen_univ, U.intersectionPairing_pow_pow hI (U := ⊤) isOpen_univ trivial trivial] at this
  exact (U.pairing_zero_iff hI isOpen_univ).2 ((mul_eq_zero.1 this).resolve_left (mul_ne_zero d0 d0))
theorem b0_pick (tb : TreeOfFamily) (ew : EdgeGroupNotDeep) (hP : MulAut.conj.range ≤ P) (l0 : MarkedLevel M) {W : Subgroup l0.Y.Q} (fr : ∀ H : Subgroup M.Q, IsOpen (H : Set M.Q) → H ⊔ l0.O.toSubgroup = ⊤ → H = ⊤) (nW : W.Normal) (om : V.ClassDyingOnMaximalSubgroups p W)
    (l : MarkedLevel M) {S : Set l.Y.Q} (fa : IsInvariantOrthogonalFamily P l S) : ∃ y : l0.O.toSubgroup, l0.q y ∉ W ∧ ∃ a ∈ S, ∀ (u : l.O.toSubgroup) (m : ℕ), u.1 = y.1 ^ m → Commute (l.q u) a := by
  obtain ⟨T, t1, t2, t3⟩ := tb p M l S ⟨fa.1, fa.2.1, fa.2.2.1, fun k hk => fa.2.2.2 k (hP (by obtain ⟨g, rfl⟩ := hk; exact ⟨g, rfl⟩))⟩
  by_contra hn
  obtain ⟨v, hv⟩ := ew p M l0 W T fr nW om (fun y hy => by
    obtain ⟨n, e⟩ := M.pro l.O.toSubgroup l.O.isOpen inferInstance
    have mem : y ^ p ^ n ∈ l.O.toSubgroup := e ▸ l.O.toSubgroup.pow_index_mem y
    obtain ⟨c, t, hy⟩ := hy
    exact ⟨n, t2 ⟨_, mem⟩ (b0_ker l ⟨c, t, pow_mem hy _⟩ mem)⟩) (fun e u hu => by
    by_contra hw
    obtain ⟨a, ha, hc⟩ := t3 e
    exact hn ⟨u, hw, a, ha, fun u' m hm => hc u' (by rw [hm]; exact mem_stabilizer_iff.1 (pow_mem (mem_stabilizer_iff.2 hu) m))⟩)
  exact (t1 v).elim fun g hg => hg (hv g)
theorem b0_of (lv : ExistsDeepLevels₂) (tb : TreeOfFamily) (ew : EdgeGroupNotDeep) (pj : LevelProjectionFormula) (kc : OrthogonalLinesFiniteClasses) : B0 := by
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
  have D : ∀ (l : MarkedLevel M) N, N ≤ l.O → ∀ k ∈ P, ∀ k' ∈ P, ∀ n, OrthogonalOnLevel l ((k (y N).1) ^ n) ((k' (y N).1) ^ n) := fun l N le k hk k' hk' n =>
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
  have yO : ∀ l : MarkedLevel M, ∀ k ∈ P, ∀ k' ∈ P, ∀ n, OrthogonalOnLevel l ((k y0) ^ n) ((k' y0) ^ n) := fun l k hk k' hk' n =>
    icl {z | OrthogonalOnLevel l ((k z) ^ n) ((k' z) ^ n)} l.O (b0_cl l ((ck k hk).pow n) ((ck k' hk').pow n)) fun N' le => D l N' le k hk k' hk' n
  have nc : y0 ∉ Cusp M.x := fun h => w0 (by rw [b0_ker l0 h m0]; exact W.one_mem)
  have y01 : y0 ≠ 1 := fun e => nc ⟨M.o, 1, by rw [e]; exact one_mem _⟩
  obtain ⟨yy, my, dy, uy⟩ := b0_root M y01
  obtain ⟨T0, hT0⟩ := kc p M {z | ∃ k ∈ P, z = k y0} (by
    rintro _ ⟨k, hk, rfl⟩ _ ⟨k', hk', rfl⟩ l g n
    have := yO l k hk (MulAut.conj g * k') (mul_mem (hP ⟨g, rfl⟩) hk') n
    simpa [conj_pow] using this)
  choose! ρ r1 r2 r3 using fun (d : M.Q) (h : d ≠ 1) => b0_root M h
  refine ⟨yy, my, fun ⟨c, t, h⟩ => nc ⟨c, t, b0_min h dy⟩, T0.image ρ, fun k hk => ?_⟩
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
end ProPGrothendieck.SO.M
