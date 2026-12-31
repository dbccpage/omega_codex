import Gln.GaussianModel.FormsAsCovers.Cover.ClassField.Abelian

noncomputable section
namespace FormsAsCovers.Cover.ClassField
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Far Filter Topology Powers Powers.Points NumberField
open CoverField (toPow ext_legs)
open FormsAsCovers.Graph (base)
open Shtuka (Kbar)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] {ι : Type} [Finite ι] {F F' : CoverField L}

namespace Receives
variable (h : Receives n F) (G : Weil F)

def idle : Subgroup G.Z := G.Z.ker ⊓ G.second.fixing h.emb.range

variable {h G}

theorem mem_inertSubgroup_iff {z} : z ∈ h.idle G ↔ G.Z.pos z = 0 ∧ ∀ ⦃ι : Type⦄ [Finite ι] (X : Lin.Sub _ ι), G.second z (h.emb X) = h.emb X := by simp [idle, Action.mem_fixing]

theorem mem_overLeg_of_mem_classFieldSubgroup {z} (m : z ∈ h.idle G) : ⟨z, m.1⟩ ∈ G.overLeg (base n) :=
  Weil.mem_overLeg.2 fun _ _ Z leg => by simpa [h.emb_leg₂ leg] using (mem_inertSubgroup_iff.1 m).2 (Sht.leg₂ L _ (F.incl Z))

variable (h G)

theorem iff_forall_mem_classFieldSubgroup (le : F'.field ≤ F.field) (leg : legField L (base n) ≤ F'.field) :
    Receives n F' ↔ ∀ g : G.Z.ker, (∀ ⦃ι : Type⦄ [Finite ι] (X : Lin.Sub _ ι), G.act g (SubField.inclusion le X) = SubField.inclusion le X) → g.1 ∈ h.idle G := by
  refine ⟨fun k g fix => mem_inertSubgroup_iff.2 ⟨g.2, fun _ _ X => ?_⟩, fun idle => ⟨leg, fun _ _ X => ?_⟩⟩
  · rw [← k.sqMap_emb X h le]; exact ext_legs ((G.second g).comp (sqMap le)) _ (by simp) (by simpa using fix) _
  obtain ⟨A, -, (e : sqMap le A = _)⟩ : (sqMap le).range (h.emb X) := by
    refine G.mem_of_fixed (fun _ _ Z m => ?_) fun y z fix => ?_
    · obtain ⟨Y, e⟩ := F'.field.exists_incl (F'.int_le m)
      obtain rfl : SubField.inclusion le Y = Z := F.incl.eq_iff.1 (by simpa)
      exact ⟨⟨_, trivial, sqMap_leg₁ le Y⟩, _, trivial, sqMap_leg₂ le Y⟩
    have a := idle y fun _ _ Z => by simpa using fix ((sqMap le).range_self (F'.leg₁ Z))
    have b := idle z fun _ _ Z => by simpa using fix ((sqMap le).range_self (F'.leg₂ Z))
    exact (h.pair_emb X (mem_overLeg_of_mem_classFieldSubgroup a) z).trans ((mem_inertSubgroup_iff.1 (mul_mem (inv_mem a) b)).2 X)
  exact (SitedFieldEmbedding.range_apply _).2 ⟨A, by rw [← toPow_sqMap le, e, h.toPow_emb]⟩

variable [Subsingleton (InfinitePlace (Fld n))]

instance normal_classFieldSubgroup : (h.idle G).Normal := ⟨fun t m z => mem_inertSubgroup_iff.2 ⟨by simp [(mem_inertSubgroup_iff.1 m).1], fun _ _ X => by
  obtain ⟨Y, e⟩ := h.exists_diag G (phase _ z) X
  have := congrArg (G.pair (phase _ z).1⁻¹ (phase _ z).1⁻¹ ·) ((mem_inertSubgroup_iff.1 m).2 Y)
  simp only [e, Weil.second_eq, Weil.pair_pair, mul_one, mul_inv_cancel] at this
  rw [show (phase _ z).1 * t * (phase _ z).1⁻¹ = z * t * z⁻¹ by rw [val_phase, G.Z.real_comm, mul_assoc z, G.Z.real_comm]; group] at this
  exact this.trans (G.second.one_apply _)⟩⟩

theorem exists_fixed : ∃ (Z : _) (M : Integers.Cover (thetaCode L) Z), Receives n (.of M) ∧
    ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, M.field X ↔ F.field X ∧ ∀ g ∈ h.idle G, G.N.act g X = X := by
  have closed : IsClosed (h.idle G : Set G.Z) := G.Z.isCompact_ker.isClosed.inter (Action.isClosed_fixing ..)
  obtain ⟨M, iff, act⟩ := G.N.exists_quotient (G.Z.toQuotient _ closed inf_le_left)
  simp only [G.eq, show ∀ g, G.Z.toQuotient _ closed inf_le_left g = 1 ↔ g ∈ h.idle G from fun _ => GaussianFoundations.Flow.toQuotient_eq_one] at iff
  refine ⟨_, M, (h.iff_forall_mem_classFieldSubgroup G (fun _ _ _ m => (iff.1 m).1) fun _ _ Z m => iff.2 ⟨h.leg_le m, fun g idle => ?_⟩).2 fun g fix =>
    GaussianFoundations.Flow.toQuotient_eq_one.1 (M.faithful (G.Z.toQuotient _ closed inf_le_left g) g.2 fun _ _ X m => ?_), iff⟩
  · obtain ⟨Z, rfl⟩ := F.field.exists_incl (h.leg_le m)
    exact (G.incl_act Z g).symm.trans (congrArg _ (Weil.mem_overLeg.1 (mem_overLeg_of_mem_classFieldSubgroup idle) m))
  · obtain ⟨X, rfl⟩ := M.field.exists_incl m
    have e := SubField.incl_inclusion (N := F.field) (fun _ _ _ m => (iff.1 m).1) X
    rw [act _ m, ← e]; exact (G.incl_act ..).symm.trans (congrArg _ (fix X))

end Receives

variable [Subsingleton (InfinitePlace (Fld n))]

variable (L n) in
theorem exists_least : ∃ F : CoverField L, Receives n F ∧ Nonempty (Weil F) ∧ ∀ F' : CoverField L, Receives n F' → F.field ≤ F'.field := by
  obtain ⟨_, M, h, iff⟩ := (receives_bar L n).exists_fixed (absolute L)
  refine ⟨_, h, ⟨.of M⟩, fun F k _ _ X m => (absolute L).N.facts.intermediate F.int_le ((le_bar F).trans (absolute L).eq.ge) ((absolute L).eq.ge (iff.1 m).1)
    fun g fix => (iff.1 m).2 _ (((receives_bar L n).iff_forall_mem_classFieldSubgroup _ (le_bar F) k.leg_le).1 k g fun _ _ Y => (Kbar L).incl.eq_iff.1 ?_)⟩
  simp only [Weil.incl_act, SubField.incl_inclusion]; exact fix _ _ (F.field.incl_mem Y)

variable (L n)

def classField : CoverField L := (exists_least L n).choose

theorem receives_class : Receives n (classField L n) := (exists_least L n).choose_spec.1

def classGroup : Weil (classField L n) := (exists_least L n).choose_spec.2.1.some

variable {L n}

theorem receives_iff : Receives n F ↔ (classField L n).field ≤ F.field := ⟨(exists_least L n).choose_spec.2.2 F, (receives_class L n).mono⟩

variable (G : Weil (classField L n))

theorem eq_of_second {y z} (pos : G.Z.pos y = G.Z.pos z)
    (e : ∀ ⦃ι : Type⦄ [Finite ι] (X : Lin.Sub _ ι), G.second y ((receives_class L n).emb X) = G.second z ((receives_class L n).emb X)) : y = z := by
  obtain ⟨_, M, h, iff⟩ := (receives_class L n).exists_fixed G
  exact mul_inv_eq_one.1 (G.N.faithful _ (by simp [pos]) fun _ _ X m => (iff.1 (receives_iff.1 h (G.eq.le m))).2 _
    (Receives.mem_inertSubgroup_iff.2 ⟨by simp [pos], fun _ _ X => by rw [Action.mul_apply, e, Action.inv_apply_apply]⟩))

theorem exists_artin : ∃ f : IdeleClass₂ n →ₜ* G.Z, (∀ c, G.Z.pos (f c) = Ideles.pos c) ∧
    ∀ {ι : Type} [Finite ι] (c) (X : Lin.Sub _ ι), (receives_class L n).emb (shift L n c X) = G.second (f c) ((receives_class L n).emb X) := by
  have h := receives_class L n
  have all (c) : ∃ z, G.Z.pos z = Ideles.pos c ∧ ∀ {ι : Type} [Finite ι] (X : Lin.Sub _ ι), G.second z (h.emb X) = h.emb (shift L n c X) := by
    obtain ⟨g, -, e⟩ := h.exists_shift G c
    exact ⟨g * G.time (Ideles.pos c), by simp [G.Z.mem_ker.1 g.2], fun X => by rw [e, Action.mul_apply]; exact ext_legs _ _ (by simp) (by simp) _⟩
  choose f pos e using all
  have : Continuous fun c => phase _ (f c) := continuous_of_isClosed_graph <| by
    convert isClosed_iInter fun ι : Type => isClosed_iInter fun _ : Finite ι => isClosed_iInter fun X : Lin.Sub _ ι => isClosed_eq
      ((G.second.continuous (h.emb X)).comp (show Continuous fun p : IdeleClass₂ n × G.Z.ker => G.Z.real (Ideles.pos p.1) * p.2 by fun_prop))
      (h.emb.continuous.comp ((shift L n).continuous X).fst') using 1
    refine Set.ext (Prod.forall.2 fun c g => ?_); simp only [Set.mem_iInter]
    refine ⟨fun eq _ _ X => ?_, fun all => Subtype.ext ?_⟩
    · obtain rfl : phase _ (f c) = g := eq
      simp [pos, G.Z.real_neg, e]
    · rw [val_phase, pos, G.Z.real_neg, inv_mul_eq_iff_eq_mul]
      exact eq_of_second G (by simp [pos, G.Z.mem_ker.1 g.2]) fun _ _ X => (e c X).trans (all _ _ X).symm
  exact ⟨⟨.mk' f fun a b => eq_of_second G (by simp [pos]) (by simp [Action.mul_apply, e]),
    ((G.Z.continuous_real.comp Ideles.continuous_pos).mul this.subtype_val).congr (by simp [pos, G.Z.real_neg])⟩, pos, fun c X => (e c X).symm⟩

def artin : IdeleClass₂ n →ₜ* G.Z := (exists_artin G).choose

@[simp] theorem pos_artin (c) : G.Z.pos (artin G c) = Ideles.pos c := (exists_artin G).choose_spec.1 c

theorem emb_shift (c) (X : Lin.Sub _ ι) : (receives_class L n).emb (shift L n c X) = G.second (artin G c) ((receives_class L n).emb X) :=
  (exists_artin G).choose_spec.2 c X

theorem act_artin (c) {Z : Lin.Sub _ ι} (m : legField L (base n) ((classField L n).incl Z)) : G.act (artin G c) Z = (classField L n).flow (Ideles.pos c) Z := by
  have := emb_shift G c (Sht.leg₂ L _ ((classField L n).incl Z))
  rw [shift_leg₂ c m, ← CoverField.incl_flow, Receives.emb_leg₂ _ m, Receives.emb_leg₂ _ (CoverField.incl_flow _ _ Z ▸ legField_frob m _)] at this
  simpa using this.symm

theorem mem_overLeg_iff {g} : g ∈ G.overLeg (base n) ↔ ∃ c, artin G c = g := by
  refine ⟨fun m => ?_, fun ⟨c, e⟩ => Weil.mem_overLeg.2 fun _ _ Z m => by rw [← e, act_artin G c m, ← pos_artin G, e, G.Z.mem_ker.1 g.2, CoverField.flow_zero]⟩
  obtain ⟨c, e⟩ := (receives_class L n).exists_class G m
  exact ⟨c, eq_of_second G (by simp [G.Z.mem_ker.1 g.2, mem_normOne.1 c.2]) fun _ _ X => by rw [e, emb_shift]⟩

theorem commute_overLeg {a b} (x : a ∈ G.overLeg (base n)) (y : b ∈ G.overLeg (base n)) : Commute a b := by
  obtain ⟨⟨c, x⟩, d, y⟩ := And.intro ((mem_overLeg_iff G).1 x) ((mem_overLeg_iff G).1 y)
  exact Subtype.ext (show Commute a.1 b.1 from x ▸ y ▸ (Commute.all c d).map _)

end FormsAsCovers.Cover.ClassField
