import Mathlib
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.BrauerNesbittIrreducible
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy.FixedFieldDescent
open Matrix Module
variable {G K : Type} [Group G] [Field K] {n : ℕ} (ρ : G →* Matrix (Fin n) (Fin n) K) {H Γ : Subgroup G}

def Stab (H : Subgroup G) (V : Submodule K (Fin n → K)) : Prop := ∀ h ∈ H, ∀ v ∈ V, ρ h *ᵥ v ∈ V
def Irr (H : Subgroup G) : Prop := ∀ V, Stab ρ H V → V = ⊥ ∨ V = ⊤

theorem swap (h g : G) (v) : ρ h *ᵥ ρ g *ᵥ v = ρ g *ᵥ ρ (g⁻¹ * h * g) *ᵥ v := by
  simp only [mulVec_mulVec, ← map_mul]; group

theorem common [IsAlgClosed K] {ι V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] (A : ι → V →ₗ[K] V) {Z : Submodule K V}
    (ne : Z ≠ ⊥) (st : ∀ i, ∀ v ∈ Z, A i v ∈ Z) (cm : ∀ i j, ∀ v ∈ Z, A i (A j v) = A j (A i v)) :
    ∃ v ∈ Z, v ≠ 0 ∧ ∀ i, ∃ c : K, A i v = c • v := by
  obtain ⟨W, le, ⟨w0, s⟩, mi⟩ := exists_minimal_le_of_wellFoundedLT (fun W : Submodule K V => W ≠ ⊥ ∧ ∀ i, ∀ v ∈ W, A i v ∈ W) Z ⟨ne, st⟩
  obtain ⟨v, m, v0⟩ := W.ne_bot_iff.1 w0
  refine ⟨v, le m, v0, fun i => ?_⟩
  have := Submodule.nontrivial_iff_ne_bot.2 w0
  obtain ⟨c, hc⟩ := End.exists_eigenvalue ((A i).restrict (s i))
  obtain ⟨u, e, u0⟩ := hc.exists_hasEigenvector
  refine ⟨c, End.mem_eigenspace_iff.1 (@mi (W ⊓ End.eigenspace (A i) c) ⟨?_, fun j x h => ⟨s j x h.1, End.mem_eigenspace_iff.2 ?_⟩⟩ inf_le_left _ m).2⟩
  · exact (Submodule.ne_bot_iff _).2 ⟨u, ⟨u.2, End.mem_eigenspace_iff.2 (congrArg Subtype.val (End.mem_eigenspace_iff.1 e))⟩, by simpa using u0⟩
  · rw [cm i j x (le h.1), End.mem_eigenspace_iff.1 h.2, map_smul]

variable {ρ}

theorem Irr.schur [IsAlgClosed K] [CharZero K] (ir : Irr ρ H) (n0 : 0 < n) (nΓ : Γ.Normal) (cm : ∀ a ∈ H, ∀ b ∈ H, a * b * (b * a)⁻¹ ∈ Γ)
    (dv : ∀ g ∈ H, ∃ h ∈ H, (h ^ n)⁻¹ * g ∈ Γ) {Y : Matrix (Fin n) (Fin n) K} (t : Y.trace = 0) (c : ∀ g ∈ Γ, Commute Y (ρ g)) : Y = 0 := by
  by_contra ne
  obtain ⟨A, hA⟩ : ∃ A : G → End K (Matrix (Fin n) (Fin n) K), ∀ g X, A g X = ρ g⁻¹ * X * ρ g :=
    ⟨fun g => LinearMap.mulLeftRight K (ρ g⁻¹, ρ g), fun _ _ => rfl⟩
  have U (g) : IsUnit (ρ g) := (Group.isUnit g).map ρ
  have mul (a b X) : A a (A b X) = A (b * a) X := by simp [hA, mul_assoc]
  have iff {g X X'} : A g X = X' ↔ X * ρ g = ρ g * X' := by
    rw [← (U g).mul_right_inj, hA, ← mul_assoc, ← mul_assoc, ← map_mul]; simp
  let Z : Submodule K (Matrix (Fin n) (Fin n) K) :=
    { carrier := {X | X.trace = 0 ∧ ∀ g ∈ Γ, A g X = X}
      zero_mem' := by simp
      add_mem' := by simp +contextual
      smul_mem' := by simp +contextual }
  have eq {X} (m : X ∈ Z) {a b} (h : a * b⁻¹ ∈ Γ) : A a X = A b X := by simpa [mul] using congrArg (A b) (m.2 _ h)
  obtain ⟨X, m, x0, e⟩ := common (fun h : H => A h) (Z.ne_bot_iff.2 ⟨Y, ⟨t, fun g m => iff.2 (c g m)⟩, ne⟩)
    (fun h X m => ⟨by rw [hA, trace_mul_cycle, ← map_mul]; simpa using m.1, fun g k => (mul ..).trans (eq m (nΓ.conj_mem g k h))⟩)
    fun a b X m => by rw [mul, mul]; exact eq m (cm _ b.2 _ a.2)
  replace e (h) (k : h ∈ H) : ∃ c : K, X * ρ h = c • (ρ h * X) := (e ⟨h, k⟩).imp fun c e => by simpa using iff.1 e
  have d : X.det ≠ 0 := fun z => by
    obtain ⟨v, v0, z⟩ := exists_mulVec_eq_zero_iff.2 z
    refine (ir (LinearMap.ker (toLin' X)) fun h k v (z : X *ᵥ v = 0) => ?_).elim (fun k => v0 (k.le z)) fun k => x0 (by simpa using k)
    obtain ⟨c, e⟩ := e h k
    change X *ᵥ _ = 0
    rw [mulVec_mulVec, e, smul_mulVec, ← mulVec_mulVec, z]; simp
  obtain ⟨a, rfl⟩ := DworkFamily.C.BrauerNesbittIrreducible₂.schur n0 (ρ.comp H.subtype).toHomUnits (fun V s => ir V fun h m => s ⟨h, m⟩) X fun g => by
    obtain ⟨h, k, l⟩ := dv g g.2
    obtain ⟨c, e⟩ := e h k
    have pw (j : ℕ) : X * ρ h ^ j = c ^ j • (ρ h ^ j * X) := by
      simpa [smul_pow] using ((show SemiconjBy X (ρ h) (c • ρ h) by simpa [SemiconjBy] using e).pow_right j).eq
    have o : c ^ n = 1 := by
      have := congrArg det e
      rw [det_smul, det_mul_comm, Fintype.card_fin, det_mul] at this
      exact (right_eq_mul₀ (mul_ne_zero ((isUnit_iff_isUnit_det _).1 (U h)).ne_zero d)).1 this
    have := Commute.mul_right (a := X) (b := ρ (h ^ n)) (by simpa [o, commute_iff_eq] using pw n) (iff.1 (m.2 _ l))
    rwa [← map_mul, mul_inv_cancel_left] at this
  exact x0 (by rw [show a = 0 by simpa [n0.ne'] using m.1, zero_smul])

variable (sp : Submodule.span K (Set.range ρ) = ⊤)
include sp

theorem orbit {U : Submodule K (Fin n → K)} {v} (v0 : v ≠ 0) (h : ∀ g, ρ g *ᵥ v ∈ U) : U = ⊤ := eq_top_iff.2 fun u _ => by
  have k (X : Matrix (Fin n) (Fin n) K) : X *ᵥ v ∈ U :=
    Submodule.span_le (p := U.comap ((mulVecBilin K K).flip v)) |>.2 (Set.range_subset_iff.2 h) (sp.ge (Submodule.mem_top (x := X)))
  obtain ⟨i, (i0 : v i ≠ 0)⟩ := Function.ne_iff.1 v0
  convert k (of fun a b => if b = i then u a / v i else 0)
  ext a; simp [mulVec, dotProduct, i0]

theorem irr_or (hn : n.Prime) (nΓ : Γ.Normal) : Irr ρ Γ ∨ ∃ v ≠ 0, ∀ g ∈ Γ, ∃ c : K, ρ g *ᵥ v = c • v := by
  refine or_iff_not_imp_right.2 fun no V s => or_iff_not_imp_left.2 fun ne => ?_
  obtain ⟨W, le, ⟨w0, s⟩, mi⟩ := exists_minimal_le_of_wellFoundedLT (fun W => W ≠ ⊥ ∧ Stab ρ Γ W) V ⟨ne, s⟩
  obtain ⟨v, m, v0⟩ := W.ne_bot_iff.1 w0
  obtain ⟨U, ⟨su, d⟩, ma⟩ := exists_maximal_of_wellFoundedGT (fun U => Stab ρ Γ U ∧ finrank K W ∣ finrank K U) ⟨⊥, by simp [Stab]⟩
  obtain rfl : U = ⊤ := orbit sp v0 fun g => by
    by_cases z : W ⊓ U.comap (ρ g).mulVecLin = ⊥
    · refine @ma (W.map (ρ g).mulVecLin ⊔ U) ⟨fun h k x l => ?_, ?_⟩ le_sup_right _ (Submodule.mem_sup_left ⟨v, m, rfl⟩)
      · obtain ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩ := Submodule.mem_sup.1 l
        rw [mulVec_add]
        exact Submodule.add_mem_sup ⟨_, s _ (nΓ.conj_mem' h k g) a ha, (swap ρ h g a).symm⟩ (su h k b hb)
      · have := Submodule.finrank_sup_add_finrank_inf_eq (W.map (ρ g).mulVecLin) U
        rw [Submodule.map_inf_eq_map_inf_comap, z, Submodule.map_bot, finrank_bot, add_zero,
          ← (W.equivMapOfInjective (ρ g).mulVecLin (mulVec_injective_of_isUnit ((Group.isUnit g).map ρ))).finrank_eq] at this
        exact this ▸ dvd_add dvd_rfl d
    · exact (mi ⟨z, fun h k x l => ⟨s h k x l.1, by
        have := su _ (nΓ.conj_mem h k g) (ρ g *ᵥ x) l.2
        rwa [swap, show g⁻¹ * (g * h * g⁻¹) * g = h by group] at this⟩⟩ inf_le_left m).2
  obtain e | e := hn.eq_one_or_self_of_dvd (finrank K W) (by simpa using d)
  · refine (no ⟨v, v0, fun g k => ?_⟩).elim
    exact ((finrank_eq_one_iff_of_nonzero' (⟨v, m⟩ : W) (by simpa using v0)).1 e ⟨_, s g k v m⟩).imp fun _ e => congrArg Subtype.val e.symm
  · exact top_unique ((Submodule.eq_top_of_finrank_eq (by simpa using e)).ge.trans le)

theorem clifford [IsAlgClosed K] [CharZero K] (hn : n.Prime) (nH : H.Normal) (nΓ : Γ.Normal) [H.FiniteIndex] (lt : H.index < n)
    (cm : ∀ a ∈ H, ∀ b ∈ H, a * b * (b * a)⁻¹ ∈ Γ) (dv : ∀ g ∈ H, ∃ h ∈ H, (h ^ n)⁻¹ * g ∈ Γ) :
    Submodule.span K (Set.range fun g : Γ => ρ g) = ⊤ := by
  have iH : Irr ρ H := (irr_or sp hn nH).resolve_right fun ⟨v, v0, e⟩ => lt.not_ge <| by
    have := Fintype.ofFinite (G ⧸ H)
    have := finrank_le_of_span_eq_top (R := K) (v := fun q : G ⧸ H => ρ q.out *ᵥ v) (orbit sp v0 fun g => by
      obtain ⟨c, e⟩ := e _ (QuotientGroup.eq.1 (QuotientGroup.out_eq' (g : G ⧸ H)))
      rw [← mul_inv_cancel_left (g : G ⧸ H).out g, map_mul, ← mulVec_mulVec, e, mulVec_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    simpa [Subgroup.index] using this
  have iΓ : Irr ρ Γ := (irr_or sp hn nΓ).resolve_right fun ⟨v, v0, e⟩ => by
    have c (a) (ha : a ∈ Γ) (b) (hb : b ∈ Γ) : Commute (ρ a) (ρ b) := by
      refine toLin'.injective (LinearMap.eqLocus_eq_top.1 (orbit sp v0 fun g => ?_))
      have k (a) (ha : a ∈ Γ) : ∃ c : K, ρ a *ᵥ ρ g *ᵥ v = c • ρ g *ᵥ v :=
        (e _ (nΓ.conj_mem' a ha g)).imp fun c e => by rw [swap, e, mulVec_smul]
      obtain ⟨x, hx⟩ := k a ha
      obtain ⟨y, hy⟩ := k b hb
      simp only [LinearMap.mem_eqLocus, toLin'_apply, ← mulVec_mulVec, hx, hy, mulVec_smul]
      exact smul_comm ..
    have := iH.schur hn.pos nΓ cm dv (Y := single ⟨0, hn.pos⟩ ⟨1, hn.one_lt⟩ 1) (by simp) fun a ha => by
      rw [sub_eq_zero.1 (iH.schur hn.pos nΓ cm dv (Y := ρ a - ((ρ a).trace / n) • 1) (by simp [hn.ne_zero])
        fun b hb => (c a ha b hb).sub_left ((Commute.one_left _).smul_left _))]
      exact (Commute.one_right _).smul_right _
    simpa using congrFun₂ this ⟨0, hn.pos⟩ ⟨1, hn.one_lt⟩
  exact DworkFamily.C.BrauerNesbittIrreducible₂.burnside_span_eq_top₂ hn.pos (ρ.comp Γ.subtype).toHomUnits fun V s => iΓ V fun h m => s ⟨h, m⟩

end ArtinAllFields.EF.EveryFieldAutomorphy.FixedFieldDescent
