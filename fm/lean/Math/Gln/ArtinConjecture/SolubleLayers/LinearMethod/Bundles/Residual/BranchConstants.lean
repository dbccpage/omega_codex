import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Residual.SelmerLeadingTerm
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Residual.BalancedConstants
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles.Tr.ResidualPrimitiveTensor
open Matrix Lines Function
open Rep (Chain)
open ArtinSoluble.R.Red (marksK baseFieldRows)
open PowerSeries (constantCoeff)
attribute [local instance] R.Moduli.isCompleteNoetherianLocal_iwasawa
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} [X.Principal] {B : D.Layer} {Q : Finset D.Probe} {M : SliceTheory.Meas X} {b : Bool}
  {κ O : Type} [Field κ] [Algebra (Iwasawa X.Λbar D.Γ) κ] {x : KuriharaNumbers.BoundaryTwist D.B D.K X.Λbar κ} {y : D.Pt X.toSliceRing}
  [CommRing O] [Algebra (Iwasawa X.Λbar D.Γ) O] [IsLocalization.AtPrime O y.asIdeal] [IsLocalRing O] (hx : IsGauss x) (a : Adm B x.T.S)
include hx a

theorem iw_eq_algebraMap (r) : x.iwasawaTwist r = algebraMap _ κ (ψ X x.T r) := ResidualLeadingForm.algebraMap_iw_eq_push (A := κ) hx a r

theorem lower_algebraMap_eq {T} (le : x.T ≤ T) (r) : x.f (KuriharaNumbers.lower le (algebraMap _ _ r)) = algebraMap _ κ (ψ X T r) := by
  rw [KuriharaNumbers.BoundaryExpansions.lower_alg]
  refine (iw_eq_algebraMap hx a _).trans (congrArg _ ?_)
  simp only [ψ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, R.Setting.toTorus, ← Iwasawa.push_push, System.lower, System.push_push_map]

theorem eul_eq (hM : M.Layers) (t) {Z : Set (Place p)} (h : ∀ w ∈ Z, w ∉ x.T.S) (ps : IsPrimeSet D.K Z) : (M.baseFieldSystem t b).eul (up x) Z = Tr.eul (BranchTwistedRep X b κ) Z := by
  refine ((up x).iwasawaTwist.toMonoidHom.map_finprod_mem _ (System.finite_out ps)).trans (finprod_mem_congr rfl fun v m => ?_)
  have f := Classical.epsilon_spec (v.out.exists_isFrob D.K)
  have e := System.euler_eq_det (K := D.K) (θ := ⟨0, fun w => ((M.baseFieldSystem t b).H w).map (Ideal.Quotient.mk X.𝔓)⟩) (ResidualLeadingForm.H_axis b a hM t _ (h _ m) ⟨_, f.1⟩ f) x.iwasawaTwist
  have k : (System.univRep (K := D.K) (X.V.twist (D.branch _ b)) x.T.S).map x.iwasawaTwist = BranchTwistedRep X b κ := by
    rw [← univ_map b (iw_eq_algebraMap hx a)]; ext g i j
    rw [System.univRep_map_apply, MatRep.map_apply, Matrix.map_apply, MatRep.twistBy_apply, RingHom.map_mul, cl_coe]
  rw [inK_of_mem f.1, ← k, ← e, System.apply_euler, Polynomial.map_map]
  exact (System.apply_euler _ (up x).iwasawaTwist ..).trans (congrArg₂ _ ((ResidualLeadingForm.up_iw_eq_mapCoeff x _).trans (by simp)) (congrArg (Polynomial.map · ((M.baseFieldSystem t b).H v.out)) (RingHom.ext fun r => (ResidualLeadingForm.up_iw_eq_mapCoeff x (algebraMap _ _ r)).trans (by simp))))

variable (b) in
theorem exists_free (hM : M.Layers) (s : B.Splits Q) : ∃ (T : KuriharaNumbers.KuriharaLevel D.K) (le : x.T ≤ T), primes D.K (marksK Q) ⊆ T.S ∧
    Tr.eul (BranchTwistedRep X b κ) (T.S \ (x.T.S ∪ primes D.K (marksK Q))) ≠ 0 ∧ ∀ α β : Q → κ, ∃ F : KuriharaNumbers.Rg D.B X.Λbar T →+* PowerSeries κ,
      (∀ r, constantCoeff (F r) = x.f (KuriharaNumbers.lower le r)) ∧ (∀ q : Q, F (algebraMap _ _ (Iwasawa.of X.Λbar (cl D.K T.S q.1.τ))) = 1 + .C (α q) * .X) ∧
      (∀ q : Q, F (algebraMap _ _ (Iwasawa.of X.Λbar (cl D.K T.S q.1.φ))) = 1 - .C (β q) * .X) ∧
      ∀ t, Expansion.Lead (Fintype.card Q) (F (Edge.spec _ (Ideal.Quotient.mk X.𝔓) ((M.baseFieldSystem t b).meas T)))
        (Expansion.form (fun J => Tr.eul (BranchTwistedRep X b κ) (T.S \ (x.T.S ∪ primes D.K (marksK Q))) * (M.baseFieldSystem t b).lead (up x) (marksK Q) J) α β) := by
  have th (t) : (M.baseFieldSystem t b).Thru (up x) (marksK Q) := by
    have := ResidualLeadingForm.thru (η := (1 : B.Gal →* κ)) b hx a (fun _ _ => rfl) hM t s
    rwa [show tw x (1 : B.Gal →* κ) = x from KuriharaNumbers.BoundaryTwist.mul_one ..] at this
  obtain ⟨T, f, ne⟩ := (th true).exists_free
  have le : x.T ≤ T := fun w m => f.le (.inl m)
  have e (t) := eul_eq (b := b) hx a hM t (fun w m => m.2 ∘ .inl) (T.level.1.diff (ArtinSoluble.Bundle.level a.level (marksK Q)).stable)
  refine ⟨T, le, fun w m => f.le (.inr m), e true ▸ ne, fun α β => ?_⟩
  obtain ⟨F, F1, F2, F3⟩ := exists_arc x f le (th true).new (fun q => (iw_eq_algebraMap hx a _).trans
    ((congrArg _ (psi_eq_one_of_mem_decomposition X x.T q.1 q.1.φK q.1.isDeep.isFrob.mem_D)).trans (RingHom.map_one _))) α β
  refine ⟨F, F1, F2, F3, fun t => ?_⟩
  obtain ⟨c, c1, c2⟩ := (th t).expands le fun i => f.le (Lead.mem_plus i)
  simp only [← e t, ← c2]
  refine (Expansion.HasExpansion.of_eq ((up x).f.comp (KuriharaNumbers.lower le)) c1).lead (F.comp (Edge.spec _ (Ideal.Quotient.mk X.𝔓)))
    (fun r => (F1 _).trans (congrArg x.f (Edge.spec_map ..)).symm) (fun q => ⟨.C (α q), ?_, by simp⟩) fun q => ⟨.C (β q), ?_, by simp⟩ <;>
  rw [RingHom.map_sub, RingHom.map_one, Edge.coe_univ, RingHom.comp_apply, (Edge.extends_spec _ _).eq, Iwasawa.mapCoeff_of]
  · rw [F2]; ring
  · rw [F3]; ring

variable (G : Gal M b) (s : B.Sufficient y Q) {z : Q ⊕ Fin (rK D.toR) → D.K.toSubgroup → ZMod p → O}
  (h : IsBasis (Iwasawa X.Λbar D.Γ) (marksK Q) (BranchTwistedRep X b O) (baseFieldRows O Q) z) (g : O →ₐ[Iwasawa X.Λbar D.Γ] κ)
include s h

theorem lead_eq (hM : M.Layers) (ne : ∀ t, ∃ J, (M.baseFieldSystem t b).lead (up x) (marksK Q) J ≠ 0) : ∃ (l : Bool → κ) (u : Oˣ), l true * l false = g.toRingHom u ∧ ∀ t J,
    (M.baseFieldSystem t b).lead (up x) (marksK Q) J = Tr.eul (BranchTwistedRep X b κ) (x.T.S \ pPlaces p) * (l t * pv z g.toRingHom (fun i => cyc G x (t, i)) (Charts.sel J)) := by
  obtain ⟨T, le, sub, n, H⟩ := exists_free b hx a hM s.splits
  have nw : IsNew D.K x.T.S (marksK Q) := { (lined b O s).new with not_mem q m := q.1.not_good (a.good _ ⟨m, q.1.notMem_pPlaces⟩) }
  have l : x.T.S ⊆ T.S \ primes D.K (marksK Q) := fun w m => ⟨le m, fun k => nw.disjoint a.level.stable k m⟩
  have lv : IsLevel D.K (T.S \ primes D.K (marksK Q)) := ⟨T.level.1.diff (isPrimeSet_primes _ _).stable, a.level.2.trans l⟩
  obtain ⟨N, e, ass, pr⟩ := G.det T.S (a.R.trans le) (a.tame.mono (Set.diff_subset_diff_left le))
  obtain ⟨u, hu⟩ := arc s h ⟨D.p_ne_two, D.K_complex, lv, a.tame.mono (Set.diff_subset_diff_left l)⟩
    { nw with not_mem q m := m.2 (ArtinSoluble.Bundle.mem_primes _ _ q) } g (Set.diff_union_of_subset sub) N
  rw [eul_tower a.level lv l, Set.diff_diff, Set.union_comm] at hu
  generalize Tr.eul (BranchTwistedRep X b κ) (T.S \ (x.T.S ∪ primes D.K (marksK Q))) = E at n H hu
  obtain ⟨w, w1, w2⟩ := balance (x.f.comp (KuriharaNumbers.lower le)) ass pr (d := fun t J => E * (M.baseFieldSystem t b).lead (up x) (marksK Q) J)
    (d' := fun t J => g.toRingHom u * (E * Tr.eul (BranchTwistedRep X b κ) (x.T.S \ pPlaces p)) * pv z g.toRingHom (fun i => cyc G x (t, i)) (Charts.sel J))
    (infinite hx.inj) (fun t => (ne t).imp fun _ => mul_ne_zero n) fun α β => by
      obtain ⟨F, F1, F2, F3, F4⟩ := H α β
      refine ⟨F, F1, F4, fun t => ?_⟩
      have k (i) : cyc G x i = Chain.map (constantCoeff (R := κ)) (Chain.map F (G.c T.S i)) := by
        rw [cyc, ← G.lower x.T.S T.S le, KuriharaNumbers.Gal.chain_map, KuriharaNumbers.Gal.chain_map]; exact congrArg (Chain.map · _) (RingHom.ext F1).symm
      have : CA.IsCNL (Iwasawa X.Λbar (Cl D.K.toSubgroup T.S)) := {}
      simp only [k]
      rw [map_detAt]
      exact hu (F.comp (algebraMap _ _)) (fun r => (F1 _).trans (lower_algebraMap_eq hx a le r)) α β F2 F3 _
        fun i => Rep.map_mem_cycles (Rep.Point.mem_cycles_of_indep (G.indep T.S) (t, i)) F
  obtain ⟨v, hv⟩ := (e.isUnit.map (ψ X T)).map (algebraMap _ O)
  have : g.toRingHom v = w true * w false := by rw [w1, hv]; exact (g.commutes _).trans (lower_algebraMap_eq hx a le _).symm
  exact ⟨fun t => w t * g.toRingHom u, v * u * u, by simp only [Units.val_mul, RingHom.map_mul, this]; ring, fun t J => mul_left_cancel₀ n ((w2 t J).trans (by ring))⟩

theorem exists_volume : ∃ (N : Matrix (Bool × Fin (rK D.toR)) (Q ⊕ Fin (rK D.toR)) O) (c : Matrix (Bool × Fin (rK D.toR)) (Bool × Fin (rK D.toR)) κ),
    (∃ E : Matrix (Q ⊕ Fin (rK D.toR)) (Bool × Fin (rK D.toR)) O, N * E = 1) ∧ c.det = 1 ∧ mat (cyc G x) (fun j w => g.toRingHom ∘ z j w) = c * N.map g.toRingHom := by
  have : CA.IsCNL (Iwasawa X.Λbar (Cl D.K.toSubgroup x.T.S)) := {}
  have : CharP (Iwasawa X.Λbar (Cl D.K.toSubgroup x.T.S)) p := CharP.of_ringHom_of_ne_zero (algebraMap X.Λbar _) p (Fact.out : p.Prime).ne_zero
  obtain ⟨e, c, i, c1, c2⟩ := volume (G.volume x.T.S) ((R.Red.univ_isRep (X := X) a.level.2 b).mono Set.subset_union_left) (ArtinSoluble.Bundle.level a.level (marksK Q)).1
    (ψ X x.T) (univ_map b fun _ => rfl) (fun _ w m => reg b O _ (s.inU.noInv w m)) g x.f (iw_eq_algebraMap hx a)
  refine ⟨_, c, h.onto (lined b O s) (point b O s) i, c1, ?_⟩
  rw [mat_map]
  exact Matrix.ext fun i j => c2 _ (MatRep.cocycles_mono (Set.union_subset_union_left _ a.level.2) (cocycle_map g (h.mem j))) i

end ArtinSoluble.L.LagrangianBundles.Tr.ResidualPrimitiveTensor
