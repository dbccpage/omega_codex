import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.CoreDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.Assembly.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.Weights

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.Y
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {X : Fr p} (M : FramedMarkedGroup X)
theorem nu_gen (c : M.B.I) : M.f (M.B.z c) = X.z (M.e (.inl c)) := congrFun M.gen.1 c
theorem nu_quo (N : Subgroup M.B.Q) [N.Normal] (o : IsOpen (N : Set M.B.Q)) :
    ∃ t : X.Q →* M.B.Q ⧸ N, IsLocallyConstant t ∧ (∀ c, t (X.z (M.e (.inl c))) = M.B.z c) ∧ ∀ c, t (X.z (M.e (.inr c))) = 1 := by
  have := Subgroup.quotient_finite_of_isOpen N o
  obtain ⟨m, e⟩ := M.B.pro N o ‹_›
  obtain ⟨t, ⟨t1, t2⟩, -⟩ := X.fr (M.B.Q ⧸ N) (.of_card e) (Sum.elim (fun c => (M.B.z c : M.B.Q ⧸ N)) 1 ∘ M.e.symm)
  exact ⟨t, t1, fun c => by simpa using congrFun t2 (M.e (.inl c)), fun c => by simpa using congrFun t2 (M.e (.inr c))⟩
theorem nu_lift {σ n : Type} [Finite σ] [Fintype n] [DecidableEq n] {ρ : M.B.Q →* Matrix n n (PS p σ)} (a : IsIntegralFamily₂ ρ) (b : HasFiniteImageAtOrigin₂ ρ) :
    ∃ ρ' : X.Q →* Matrix n n (PS p σ), IsIntegralFamily₂ ρ' ∧ HasFiniteImageAtOrigin₂ ρ' ∧ ρ'.comp M.f = ρ := by
  obtain ⟨r, ⟨r1, r2⟩, -⟩ := unipotent_rp_holds.1 p X σ n (Sum.elim (fun c => ρ (M.B.z c)) (fun _ => ρ 1) ∘ M.e.symm) fun i k l I => by
    obtain ⟨c | c, rfl⟩ := M.e.surjective i <;> simp only [Function.comp, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr] <;> exact (a k l I).2 _
  have r3 : ∀ c, r (X.z (M.e (.inl c))) = ρ (M.B.z c) := fun c => by simpa using congrFun r2 (M.e (.inl c))
  have r4 : ∀ c, r (X.z (M.e (.inr c))) = 1 := fun c => by simpa using congrFun r2 (M.e (.inr c))
  refine ⟨r, r1, ?_, (unipotent_rp_holds.1 p M.B σ n (ρ ∘ M.B.z) fun i k l I => (a k l I).2 _).unique
    ⟨fun k l I => ⟨(r1 k l I).1.comp M.con.2.1, fun q => (r1 k l I).2 _⟩, funext fun i => by simpa [nu_gen] using r3 i⟩ ⟨a, rfl⟩⟩
  let c : Matrix n n (PS p σ) →* Matrix n n ℂ_[p] := (MvPowerSeries.constantCoeff : PS p σ →+* ℂ_[p]).mapMatrix.toMonoidHom
  have o : IsOpen ((c.comp ρ).ker : Set M.B.Q) := by
    convert isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun l => (b k l).isOpen_fiber ((1 : Matrix n n ℂ_[p]) k l)
    ext q
    simp only [Set.mem_iInter]
    exact Matrix.ext_iff.symm
  obtain ⟨t, t1, t2, t3⟩ := nu_quo M _ o
  have l := t1.comp (QuotientGroup.lift _ (c.comp ρ) fun _ h => h)
  have e := mem_closed_submonoid_of_generators₂ X.pro X.fr (MonoidHom.eqLocusM (c.comp r) ((QuotientGroup.lift _ (c.comp ρ) fun _ h => h).comp t))
    (isClosed_eq (continuous_matrix fun k l => (r1 k l 0).1) l.continuous) fun i => show c (r _) = QuotientGroup.lift _ _ le_rfl (t _) by
      obtain ⟨d | d, rfl⟩ := M.e.surjective i
      · rw [r3, t2]; rfl
      · rw [r4, t3, map_one, map_one]
  intro k m
  convert l.comp (· k m) using 1
  exact funext fun q => congrFun (congrFun (e q) k) m
def nuF (ν : Fam p X.E) : Fam p M.B.E := fun ι _ _ ρ => ν ι (ρ.comp M.φ)
theorem isNaturalTensorDerivation_lower_frame {w ν} (h : IsNaturalTensorDerivation X.χ w ν) : IsNaturalTensorDerivation M.B.χ w (nuF M ν) := by
  have c := M.con.2.2.1
  refine ⟨fun ρ e => h.1 _ fun a => by rw [← M.auxiliaryFullCondition.2.1]; exact e _, fun ι κ _ _ _ _ ρ ρ' a b => ?_⟩
  obtain ⟨u, v⟩ := h.2 ι κ (ρ.comp M.φ) (ρ'.comp M.φ) (a.comp c) (b.comp c)
  exact ⟨fun A e => u A ((c.tendsto' 1 1 (map_one _)).eventually e), fun r e => v (r.comp M.φ) fun x => e _⟩
theorem nu_tt {w ν T T'} (n : IsNaturalTensorDerivation X.χ w ν) (o : IsOperatorOfFamily ν T) (o' : IsOperatorOfFamily (nuF M ν) T') {O : Subgroup X.Q} {c f} (hO : IsOpen (O : Set X.Q)) (hf : IsKilledByIteratedDifferences O c f) :
    T' (f ∘ M.f) = T f ∘ M.f := by
  have an := unipotent_an_holds
  obtain ⟨N, le, hN, -, st, -⟩ := dc_of_an an p X O hO
  obtain ⟨d, ρ, φ, t, -, sp, pl⟩ := ((an p X).2 N c hN).2.2
  obtain ⟨d', ρ', φ', t', li, sp', -⟩ := ((an p M.B).2 (N.comap M.f) c (hN.preimage M.con.2.1)).2.2
  obtain ⟨x, rfl⟩ := sp f (unipotent_mono hf le le_rfl)
  choose y hy using fun i => sp' _ (Pl_comap_comp M.f M.con.2.1 (pl st (Pi.single i 1)))
  obtain ⟨r, hr⟩ := (Algebra.linearMap ℚ_[p] ℂ_[p]).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ_[p] ℂ_[p]).injective)
  have r1 : r 1 = 1 := by simpa using congr($hr 1)
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin d') (Fin d) ℚ_[p], ∀ i q, φ i (M.f q) = ∑ k, A k i * φ' k q := ⟨of fun k i => r (y i k), fun i q => by
    simpa [cb, Pi.single_apply, r1, mul_comm] using congrArg r (congrFun (hy i) q)⟩
  have e : ∀ x, cb φ x ∘ M.f = cb φ' (bc A *ᵥ x) := fun x => funext fun q => by
    simp only [cb, Function.comp, hA, mulVec, dotProduct, map_apply, Finset.sum_smul, Finset.smul_sum, ← Algebra.smul_def, smul_smul, mul_comm (φ' _ q)]
    exact Finset.sum_comm
  have i : ∀ g, A * ρ g = (ρ'.comp M.φ) g * A := fun g => Matrix.ext fun m i => by
    refine Fintype.linearIndependent_iffₛ.1 li (fun m => (A * ρ g) m i) (fun m => (ρ' (M.φ g) * A) m i) (funext fun q => ?_) m
    have u := (t.2 i).2 g (M.f q)
    rw [← M.auxiliaryFullCondition.1, map_inv M.φ] at u
    simp only [hA, (t'.2 _).2, Finset.mul_sum] at u
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_comm (γ := Fin d') (α := Fin d')]
    simpa only [mul_comm, mul_left_comm, mul_assoc] using u.symm
  have c' : Continuous (ρ'.comp M.φ) := t'.1.comp M.con.2.2.1
  rw [e, o _ _ _ t, o' _ _ _ t', e, mulVec_mulVec, mulVec_mulVec, (n.2 _ _ ρ _ t.1 c').1 A (.of_forall i)]
  rfl
theorem nu_of (tz : CommutingOperatorTraceZero) : CommutingOperatorKillsHomology₂ := by
  intro p _ X M ν n2 n3 ι _ _ ρ φ O tf hm
  have m2 := isNaturalTensorDerivation_lower_frame M n2
  obtain ⟨T, o, -⟩ := unipotent_op_holds p X 0 ν n2
  obtain ⟨T', o', -⟩ := unipotent_op_holds p M.B 0 _ m2
  obtain ⟨st, i, g, u⟩ := unipotent_ha_holds.2 p M.B ι ρ φ O tf hm
  have k := fun f => genusZero_NZ_holds p M.B 0 _ T' O f m2 o' (fun n _ _ _ r a' b' y => by
    obtain ⟨r, a, b, rfl⟩ := nu_lift M a' b'
    obtain ⟨N, h⟩ := (unipotent_rp_holds.2 p X Unit n r a).2.2.2.1 b
    rw [← tz p X Unit n r a M ν T n2 n3 o b y]
    congr 1
    exact Matrix.ext fun k l => funext fun I => congrFun (nu_tt M n2 o o' N.isOpen (h k l I)) y) st (u _ M.N.fu).1
  exact toLin'.injective (LinearMap.ext fun c => i (by
    rw [toLin'_apply]
    refine (o' ι ρ φ tf c).symm.trans ?_
    rw [k _ ((g _).1 ⟨c, rfl⟩), map_zero]
    exact (ntL φ).map_zero.symm))
end ProPGrothendieck.SurfaceGroupOuterActions.K.Y
