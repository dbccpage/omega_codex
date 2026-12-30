import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.DeepSubgroups

noncomputable section
namespace ProPGrothendieck.SO.FiniteOrbits₃
open Filter Topology Multiplicative ProPGrothendieck.SO.M
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup MarkedGroupWithDouble)
open ProPGrothendieck.SO.U (Og)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (Cusp)
section
open SemidirectProduct
variable {Q G : Type} [Group Q] [TopologicalSpace Q] [MeasureValuedCocycles.Pf Q] [Group G] [TopologicalSpace G] [MeasureValuedCocycles.Pf G] {τ : G →* MulAut Q}
theorem cm_sd (c : Continuous fun z : G × Q => τ z.1 z.2) : ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : MeasureValuedCocycles.Pf E) (j : Q →* E) (κ : E →* MulAut Q) (π : E →* G) (l : E → Q), Continuous j ∧ Function.Injective j ∧ Continuous π ∧
    π.ker = j.range ∧ (∀ e q, j (κ e q) = e * j q * e⁻¹) ∧ Continuous l ∧ l 1 = 1 ∧ τ.range ≤ κ.range ∧ ∀ e, κ e = MulAut.conj (l e) * τ (π e) := by
  let _ : TopologicalSpace (Q ⋊[τ] G) := .induced equivProd inferInstance
  have i : Topology.IsInducing (equivProd (φ := τ)) := ⟨rfl⟩
  have c1 : Continuous (left (φ := τ)) := continuous_fst.comp i.continuous
  have c2 : Continuous (right (φ := τ)) := continuous_snd.comp i.continuous
  have : IsTopologicalGroup (Q ⋊[τ] G) :=
    { continuous_mul := i.continuous_iff.2 (((c1.comp continuous_fst).mul (c.comp ((c2.comp continuous_fst).prodMk (c1.comp continuous_snd)))).prodMk ((c2.comp continuous_fst).mul (c2.comp continuous_snd)))
      continuous_inv := i.continuous_iff.2 ((c.comp (c2.inv.prodMk c1.inv)).prodMk c2.inv) }
  have := (equivProd.toHomeomorphOfIsInducing i).symm.compactSpace
  have := (equivProd.toHomeomorphOfIsInducing i).symm.totallyDisconnectedSpace
  have : MeasureValuedCocycles.Pf (Q ⋊[τ] G) := {}
  exact ⟨_, _, _, this, inl, lift MulAut.conj τ fun z => MonoidHom.ext fun q => MulEquiv.ext fun y => by simp, rightHom, left, i.continuous_iff.2 (continuous_id.prodMk continuous_const), inl_injective, c2,
    range_inl_eq_ker_rightHom.symm, fun e q => by ext <;> simp [lift, mul_assoc], c1, rfl, by rintro _ ⟨e, rfl⟩; exact ⟨inr e, by simp⟩, fun _ => rfl⟩
end
variable {p : ℕ} [Fact p.Prime] {M : MarkedGroupWithDouble p}
theorem mem_cyc_or_mem_cyc {a b t : M.Q} (ha : a ∈ Cyc t) (hb : b ∈ Cyc t) : a ∈ Cyc b ∨ b ∈ Cyc a := by
  obtain ⟨-, ε, cε, rfl, -⟩ := AbsoluteGrothendieck.MarkedGraphOfGroups.exists_padicPower M.pro t 1
  have : CompactSpace (Multiplicative ℤ_[p]) := inferInstanceAs (CompactSpace ℤ_[p])
  have r : Cyc (ε (ofAdd 1)) ≤ ε.range := Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 ⟨_, rfl⟩) (isCompact_range cε).isClosed
  obtain ⟨a, rfl⟩ := r ha
  obtain ⟨b, rfl⟩ := r hb
  have k : ∀ a b : Multiplicative ℤ_[p], a.toAdd ∣ b.toAdd → ε b ∈ Cyc (ε a) := fun a b ⟨z, h⟩ => by
    rw [show b = ofAdd (a.toAdd * z) from h]
    exact PadicInt.denseRange_natCast.induction_on (p := fun z => ε (ofAdd (a.toAdd * z)) ∈ Cyc (ε a)) z ((Subgroup.isClosed_topologicalClosure _).preimage (cε.comp (continuous_const_mul a.toAdd))) fun n => by
      rw [mul_comm, ← nsmul_eq_mul, ofAdd_nsmul, map_pow]; exact pow_mem (self_mem_cyc₆ _) n
  exact (ValuationRing.dvd_total b.toAdd a.toAdd).imp (k _ _) (k _ _)
theorem cm_down (pj : LevelProjectionFormula) {l l' : SO.M.MarkedLevel M} (le : l'.O ≤ l.O) {y z : M.Q} (h : ∀ g (m : ℕ), OrthogonalOnLevel l' (y ^ m) ((g * z * g⁻¹) ^ m)) (n : ℕ) : OrthogonalOnLevel l (y ^ n) (z ^ n) := by
  obtain ⟨I, hI⟩ := U.exists_isIntersectionPairingFamily C.intersection_numbers_exist l.Y
  intro u v hu hv
  have := l'.O.toSubgroup.quotient_finite_of_isOpen l'.O.isOpen
  have d0 : (l'.O.toSubgroup.index : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 Subgroup.index_ne_zero_of_finite
  have pw := l'.O.toSubgroup.pow_index_mem
  have := pj p M l l' le (y ^ (n * l'.O.toSubgroup.index)) (by rw [pow_mul]; exact pw _) (z ^ (n * l'.O.toSubgroup.index)) (by rw [pow_mul]; exact pw _) (fun g _ => by
    rw [← conj_pow]; exact h g _) (u ^ l'.O.toSubgroup.index) (v ^ l'.O.toSubgroup.index) (by simp [hu, pow_mul]) (by simp [hv, pow_mul])
  rw [map_pow, map_pow, U.pairing_zero_iff hI isOpen_univ, U.intersectionPairing_pow_pow hI (U := ⊤) isOpen_univ trivial trivial] at this
  exact (U.pairing_zero_iff hI isOpen_univ).2 ((mul_eq_zero.1 this).resolve_left (mul_ne_zero d0 d0))
theorem cm_b (lv : SO.M.ExistsDeepLevels₂) (tb : TreeOfFamily) (ew : EdgeGroupNotDeep) (pj : LevelProjectionFormula) {P : Subgroup (MulAut M.Q)} (hP : MulAut.conj.range ≤ P) (by' : ∀ k ∈ P, ∃ v τ, M.RaisesMarksToPower k v τ) {Z : Set M.Q} (cZ : ∀ g, ∀ z ∈ Z, g * z * g⁻¹ ∈ Z)
    (hF : ∀ N : OpenNormalSubgroup M.Q, ∃ l : SO.M.MarkedLevel M, l.O ≤ N ∧ IsOpenCharacteristicSubgroup l.O.toSubgroup ∧ ∃ S, SO.M.IsInvariantOrthogonalFamily P l S ∧ ∀ a ∈ S, ∀ z ∈ Z, ∀ (u : l.O.toSubgroup) (m : ℕ), u.1 = z ^ m → Og a (l.q u)) :
    ∃ y ∉ Cusp M.x, (∀ k ∈ P, ∀ k' ∈ P, IsOrthogonalOnAllLevels (k y) (k' y)) ∧ ∀ z ∈ Z, IsOrthogonalOnAllLevels y z := by
  obtain ⟨-, N0, hN0⟩ := lv p M
  obtain ⟨Nf, hNf⟩ := b0_fr M
  obtain ⟨l0, e0⟩ := hN0 (N0 ⊓ Nf) inf_le_left
  have fr := hNf l0.O.toSubgroup inferInstance (by rw [e0]; exact inf_le_right)
  obtain ⟨W, cW, hW⟩ := U.exists_layer_le_ker_of_exponent_class_two l0.Y
  have om := V.exponentPQuotientStatement_holds p l0.Y W hW
  have nW := C.normal_of_Cr cW
  have ck : ∀ k ∈ P, Continuous k := fun k hk => let ⟨_, _, b⟩ := by' k hk; b.1
  choose L h1 h2 S h3 h4 using hF
  choose y y1 a a1 a2 using fun N => b0_pick tb ew hP l0 fr nW om (L N) (h3 N)
  have D : ∀ (l : SO.M.MarkedLevel M) N, N ≤ l.O → ∀ k ∈ P, ∀ k' ∈ P, ∀ n, OrthogonalOnLevel l ((k (y N).1) ^ n) ((k' (y N).1) ^ n) := fun l N le k hk k' hk' n =>
    b0_down pj hP ((h1 N).trans le) (fun k hk k' hk' m => b0_lev by' (h2 N) (h3 N) (a1 N) (a2 N) hk hk' m) hk hk' n
  have D' : ∀ (l : SO.M.MarkedLevel M) N, N ≤ l.O → ∀ z ∈ Z, ∀ n, OrthogonalOnLevel l ((y N).1 ^ n) (z ^ n) := fun l N le z hz => cm_down pj ((h1 N).trans le) fun g m u v hu hv => by
    obtain ⟨I, hI⟩ := U.exists_isIntersectionPairingFamily C.intersection_numbers_exist (L N).Y
    obtain o | o := eq_or_ne ((L N).q v) 1
    · exact (U.pairing_zero_iff hI isOpen_univ).2 (U.u_cm hI isOpen_univ (o ▸ Commute.one_right _))
    · exact orthogonal_of_commute_orthogonal hI (h4 N _ (a1 N) _ (cZ g z hz) v m hv) (fun e => (h3 N).2.1 (e ▸ a1 N)) o (a2 N u m hu) (.refl _)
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
  refine ⟨y0, fun h => w0 (by rw [b0_ker l0 h m0]; exact W.one_mem), fun k hk k' hk' l g n => ?_, fun z hz l g n => ?_⟩
  · simpa [conj_pow] using yO l k hk (MulAut.conj g * k') (mul_mem (hP ⟨g, rfl⟩) hk') n
  rw [← conj_pow]
  exact icl {w | OrthogonalOnLevel l (w ^ n) ((g * z * g⁻¹) ^ n)} l.O (b0_cl l (continuous_pow n) continuous_const) fun N' le => D' l N' le _ (cZ g z hz) n
end ProPGrothendieck.SO.FiniteOrbits₃
