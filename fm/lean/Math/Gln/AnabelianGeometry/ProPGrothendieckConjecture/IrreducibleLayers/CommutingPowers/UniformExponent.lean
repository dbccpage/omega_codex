import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CommutingPowers.OneBlock

noncomputable section
namespace ProPGrothendieck.IR
open Module
variable {p : ℕ} [Fact p.Prime]
theorem commute_pow_uniform_exponent (jb : ProjectivePGroupCommutingPowers) (r : ℕ) : ∃ M ≠ 0, ∀ (V N : Type) [AddCommGroup V] [Module ℂ_[p] V] [FiniteDimensional ℂ_[p] V] [Nontrivial V] [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [CompactSpace N]
    (ρ : N →* End ℂ_[p] V), finrank ℂ_[p] V = r → Submodule.span ℂ_[p] (Set.range ρ) = ⊤ → (∀ (φ : V →ₗ[ℂ_[p]] ℂ_[p]) v, Continuous fun u => φ (ρ u v)) → (∀ u a, (ρ u).HasEigenvalue a → ‖a - 1‖ < 1) →
    (∀ u v, ∃ n ≠ 0, Commute (ρ u ^ n) (ρ v ^ n)) → ∀ u v, Commute (ρ u ^ M) (ρ v ^ M) := by
  choose m m0 bl using commute_pow_of_pow_eq_scalar (p := p) jb
  refine ⟨r.factorial * ∏ i ∈ Finset.range (r + 1), m i, mul_ne_zero r.factorial_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => m0 i), fun V N _ _ _ _ _ _ _ _ ρ hr sp c g t u v => ?_⟩
  let S : Set N := {u | ∀ n ≠ 0, ∀ b, Commute b (ρ (u ^ n)) → Commute b (ρ u)}
  have s1 (a b : S) : Commute (ρ a) (ρ b) := by
    obtain ⟨n, n0, e⟩ := t a b
    rw [← map_pow, ← map_pow] at e
    exact b.2 n n0 _ (a.2 n n0 _ e.symm).symm
  have i w x : ρ w⁻¹ * (ρ w * x) = x := by rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  have cj w b z (e : Commute b (ρ z)) : Commute (ρ w * b * ρ w⁻¹) (ρ (w * z * w⁻¹)) := by
    simp only [commute_iff_eq, map_mul, mul_assoc, i]
    rw [e.left_comm]
  have s2 (w : N) (a : S) : w⁻¹ * a * w ∈ S := fun n n0 b e => by
    have := cj w _ _ e
    rw [← conj_pow, show w * (w⁻¹ * a * w) * w⁻¹ = a by group] at this
    replace := cj w⁻¹ _ _ (a.2 n n0 _ this)
    rwa [inv_inv, mul_assoc (ρ w), i, mul_assoc b, ← map_mul, inv_mul_cancel, map_one, mul_one] at this
  have s3 u : ∃ n ≠ 0, u ^ n ∈ S := by
    obtain ⟨_, ⟨n, n0, rfl⟩, mx⟩ := exists_maximal_of_wellFoundedGT (fun T => ∃ n ≠ 0, T = (Subalgebra.centralizer ℂ_[p] {ρ (u ^ n)}).toSubmodule) ⟨_, 1, one_ne_zero, rfl⟩
    refine ⟨n, n0, fun k k0 b e => Eq.symm (mx ⟨n * k, mul_ne_zero n0 k0, rfl⟩ ?_ (by rintro _ rfl; rw [pow_mul]; exact e.symm) _ rfl)⟩
    rintro b e _ rfl
    rw [pow_mul, map_pow]
    exact Commute.pow_left (e _ rfl) k
  let W (w : S → ℂ_[p]) : Submodule ℂ_[p] V := ⨅ s : S, (ρ s).eigenspace (w s)
  have mW {w x} : x ∈ W w ↔ ∀ s : S, ρ s x = w s • x := by simp [W]
  let _ : MulAction N (S → ℂ_[p]) :=
    { smul := fun g w s => w ⟨_, s2 g s⟩
      one_smul := fun w => funext fun s => congrArg w (Subtype.ext (by simp))
      mul_smul := fun a b w => funext fun s => congrArg w (Subtype.ext (by simp [mul_assoc])) }
  have mp g w x (h : x ∈ W w) : ρ g x ∈ W (g • w) := mW.2 fun s => by
    rw [← map_smul, show (g • w) s • x = _ from (mW.1 h ⟨_, s2 g s⟩).symm, ← End.mul_apply, ← End.mul_apply, ← map_mul, ← map_mul]
    simp [mul_assoc]
  have nz g x (h : x ≠ 0) : ρ g x ≠ 0 := fun z => h (by rw [← End.one_apply (R := ℂ_[p]) x, ← i g 1, mul_one, End.mul_apply, z, map_zero])
  have tp : iSup W = ⊤ := by
    refine (irreducible_of_span_end_eq_top sp _ ?_).resolve_left fun z => ?_
    · rintro _ ⟨g, rfl⟩
      exact (iSup_le fun w x h => Submodule.mem_iSup_of_mem _ (mp g w x h) : iSup W ≤ (iSup W).comap (ρ g))
    · obtain ⟨T, ⟨T0, st⟩, mn⟩ := exists_minimal_of_wellFoundedLT (fun T : Submodule ℂ_[p] V => T ≠ ⊥ ∧ ∀ s : S, ∀ x ∈ T, ρ s x ∈ T) ⟨⊤, top_ne_bot, fun _ _ _ => trivial⟩
      have := Submodule.nontrivial_iff_ne_bot.2 T0
      have (s : S) : ∃ a, T ≤ (ρ s).eigenspace a := by
        obtain ⟨a, e⟩ := End.exists_eigenvalue ((ρ s).restrict (st s))
        obtain ⟨x, e⟩ := e.exists_hasEigenvector
        exact ⟨a, (mn (y := T ⊓ _) ⟨(Submodule.ne_bot_iff _).2 ⟨x, ⟨x.2, End.mem_eigenspace_iff.2 (congrArg Subtype.val e.apply_eq_smul)⟩, by simpa using e.2⟩,
          fun s' y h => ⟨st s' y h.1, End.mapsTo_genEigenspace_of_comm (s1 s s') a 1 h.2⟩⟩ inf_le_left).trans inf_le_right⟩
      choose w h using this
      exact T0 (eq_bot_iff.2 ((le_iInf h).trans ((le_iSup W w).trans z.le)))
  have id : iSupIndep W := (End.independent_iInf_maxGenEigenspace_of_forall_mapsTo (fun s : S => ρ s) fun a b φ => End.mapsTo_genEigenspace_of_comm (s1 b a) φ ⊤).mono
    fun w => iInf_mono fun s => (End.genEigenspace _ _).mono le_top
  have := id.fintypeNeBotOfFiniteDimensional
  refine LinearMap.eqLocus_eq_top.1 (eq_top_iff.2 (tp.ge.trans (iSup_le fun w => ?_)))
  by_cases z : W w = ⊥
  · exact z ▸ bot_le
  have := Submodule.nontrivial_iff_ne_bot.2 z
  obtain ⟨x₀, h₀, z⟩ := (Submodule.ne_bot_iff _).1 z
  let H := MulAction.stabilizer N w
  have ob : MulAction.orbit N w ⊆ {w | W w ≠ ⊥} := by
    rintro _ ⟨g, rfl⟩
    exact (Submodule.ne_bot_iff _).2 ⟨_, mp g w x₀ h₀, nz g x₀ z⟩
  have fn : {w | W w ≠ ⊥}.Finite := Finite.of_fintype {w // W w ≠ ⊥}
  have pw u : u ^ r.factorial ∈ H := by
    refine H.pow_mem_of_index_ne_zero_of_dvd ?_ u fun k k0 l => Nat.dvd_factorial k0 (l.trans ?_) <;> rw [MulAction.index_stabilizer]
    · exact Set.ncard_ne_zero_of_mem (MulAction.mem_orbit_self w) (fn.subset ob)
    · exact (Set.ncard_le_ncard ob fn).trans ((Nat.card_eq_fintype_card (α := {w // W w ≠ ⊥})).trans_le (hr ▸ id.subtype_ne_bot_le_finrank))
  have st (g : H) x (h : x ∈ W w) : ρ g x ∈ W w := by have := mp g w x h; rwa [g.2] at this
  have : CompactSpace H := isCompact_iff_compactSpace.1 (IsClosed.isCompact (by
    rw [show (H : Set N) = ⋂ s : S, ⋂ φ : V →ₗ[ℂ_[p]] ℂ_[p], {g | (φ ∘ₗ (ρ s - algebraMap ℂ_[p] _ (w s))) (ρ g x₀) = 0} from Set.ext fun g => ?_]
    · exact isClosed_iInter fun s => isClosed_iInter fun φ => isClosed_eq (c _ _) continuous_const
    · simp only [Set.mem_iInter]
      refine ⟨fun h s φ => by simp [mW.1 (st ⟨g, h⟩ x₀ h₀) s], fun h => funext fun s => smul_left_injective _ (nz g x₀ z) ?_⟩
      exact (mW.1 (mp g w x₀ h₀) s).symm.trans (sub_eq_zero.1 ((forall_dual_apply_eq_zero_iff _ _).1 (h s)))))
  let σ : H →* End ℂ_[p] (W w) := ⟨⟨fun g => (ρ g).restrict (st g), by ext; simp⟩, fun a b => by ext; simp⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem m (Finset.mem_range.2 (Nat.lt_succ_of_le (hr ▸ (W w).finrank_le)))
  have := (bl _ (W w) H σ rfl (fun φ x => by
      obtain ⟨φ, rfl⟩ := φ.exists_extend
      exact (c φ x).comp continuous_subtype_val) (fun u a e => by
      obtain ⟨x, e⟩ := e.exists_hasEigenvector
      exact g u a (End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.2 (congrArg Subtype.val e.apply_eq_smul), by simpa using e.2⟩)) (fun u => by
      obtain ⟨n, n0, s⟩ := s3 u
      exact ⟨n, n0, w ⟨_, s⟩, (map_pow ..).symm.trans (LinearMap.ext fun x => Subtype.ext (mW.1 x.2 ⟨_, s⟩))⟩) ⟨_, pw u⟩ ⟨_, pw v⟩).pow_pow k k
  intro x h
  simp only [← map_pow] at this ⊢
  simp only [hk, pow_mul]
  exact congrArg Subtype.val (LinearMap.congr_fun this.eq ⟨x, h⟩)
end ProPGrothendieck.IR
