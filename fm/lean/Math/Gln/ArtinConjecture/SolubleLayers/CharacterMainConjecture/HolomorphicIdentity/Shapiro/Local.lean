import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.Shapiro.HodgeCorestriction
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.Shapiro.Embeddings
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Places
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Exponential
noncomputable section
namespace ArtinSoluble.C.Mix.HolomorphicIdentity.Shapiro₂
open Lines P.Fn
open PadicHodge (Qp Γ epsL)
variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {K L : LimitField p} {S : Set (Place p)} {F : Z.Flip B} {τ : GQ} {b : Bool} {x l : 𝔾 p}
  {ν : Type} [Fintype ν] [DecidableEq ν] {V : MatRep L.toSubgroup ν (Qp p)} {ψ : Z.Twist K}

theorem inK_mul {H : Subgroup (𝔾 p)} (a : x ∈ H) (b : l ∈ H) : inK H (x * l) = inK H x * inK H l := by
  rw [inK_of_mem a, inK_of_mem b, inK_of_mem (mul_mem a b)]; rfl

variable (B) in
def dh (x : 𝔾 p) : Γ p →* 𝔾 p := .mk' (decAt B x) fun _ _ => by simp [decAt, mul_assoc]

theorem dh_eq_conj_dec (s) : dh B x s = x⁻¹ * B.dec 1 s * x := rfl
theorem continuous_dh : Continuous (dh B x) := (continuous_const.mul (B.dec 1).continuous).mul continuous_const
theorem cj_dh_eq_dh_mul_inv : cj l (dh B x) = dh B (x * l⁻¹) := MonoidHom.ext fun _ => by simp [conjHom_apply₃, dh_eq_conj_dec, mul_assoc]
theorem ofAbsGaloisRat_loc_eq_dh (g s) : ofAbsGaloisRat p (B.loc g s) = dh B (ofAbsGaloisRat p g) s := B.dec_mul_left (g := 1) (h := g) (s := s)
theorem dh_dec_mul_eq_dh_conj (t s) : dh B (B.dec 1 t * x) s = dh B x (t⁻¹ * s * t) := by simp [dh_eq_conj_dec, mul_assoc]

theorem cont_on : ContinuousOn (fun s => inK K.toSubgroup (dh B x s)) (K.toSubgroup.comap (dh B x)) :=
  Topology.IsInducing.subtypeVal.continuousOn_iff.2 ((continuous_dh (B := B) (x := x)).continuousOn.congr fun _ m => congrArg _ (inK_of_mem m))

theorem frame_H {t : Typ B} (fr : Frame t K) (i) : fr.H i = K.toSubgroup.comap (dh B (fr.base i)) := Subgroup.closure_eq (.comap (dh B _) _)

variable (V) in
def act (g : 𝔾 p) : Module.End (Qp p) (ν → Qp p) := (V (inK _ g)).mulVecLin

theorem group_eq (g) : locGroup B L g = L.toSubgroup.comap (dh B (ofAbsGaloisRat p g)) := by
  simp only [locGroup, ofAbsGaloisRat_loc_eq_dh]; exact Subgroup.closure_eq (.comap (dh B _) _)

theorem localElementInGaloisGroup_eq (g) : localElementInGaloisGroup B L g = fun s => inK _ (dh B (ofAbsGaloisRat p g) s) := funext fun s => congrArg _ (ofAbsGaloisRat_loc_eq_dh g s)

theorem isExt (ind : F.Induces τ) (lek : ∀ g ∈ K, toAbsoluteGalois p g ∈ F.k) (h : toAbsoluteGalois p x ∈ em F τ b) :
    P.IsExt (Z.resDeg F.k F.v) (K.toSubgroup.comap (dh B x)) :=
  ⟨K.isOpen.preimage continuous_dh, fun s m => (loc_mem ind h s).1 (by simpa [dh_eq_conj_dec, B.toAbsoluteGalois_decomposition_eq_local, mul_assoc, ← mul_loc] using lek _ m)⟩

variable (F ψ) in
def Hod (b : Bool) (c : K.toSubgroup → Qp p) (x : 𝔾 p) (τ : ZMod (Z.resDeg F.k F.v)) : Prop :=
  (fun s => c (inK _ (dh B x s))) ∈ hod b (K.toSubgroup.comap (dh B x)) (P.ofChar fun s => ψ (inK _ (dh B x s))) (P.idem p _ τ)

theorem frame_iff (ind : F.Induces τ) (lek : ∀ g ∈ K, toAbsoluteGalois p g ∈ F.k) (fr : Frame (.flip F τ) K) (hyp : fr.Hyp (B.P false) ψ)
    {c : K.toSubgroup → Qp p} (cc : Continuous c) (z : ∀ a b, c (a * b) = c a + ψ a * c b) :
    (∀ i, (fun s => c (inK _ (decAt B (fr.base i) s))) ∈ fr.sub (B.P false) ψ i) ↔ ∀ b x, toAbsoluteGalois p x ∈ em F τ b → Hod F ψ b c x 0 := by
  obtain ⟨f0, ⟨s₁, n₁⟩, ov⟩ := em_over ind
  have := NeZero.of_pos f0
  obtain ⟨d, -, hd⟩ := P.exists_overHom (p := p) (f := Z.resDeg F.k F.v)
  obtain ⟨r⟩ : Nonempty (P.Roots p) := P.Disc.nonempty_roots
  have tq : ∀ s x, toAbsoluteGalois p (B.dec 1 s * x) = B.loc 1 s * toAbsoluteGalois p x := by simp [B.toAbsoluteGalois_decomposition_eq_local]
  have key : ∀ i b t, toAbsoluteGalois p (B.dec 1 t * fr.base i) ∈ em F τ b →
      ((fun s => c (inK _ (decAt B (fr.base i) s))) ∈ fr.sub (B.P false) ψ i ↔ Hod F ψ b c (B.dec 1 t * fr.base i) 0) := fun i b t m => by
    refine Iff.trans (b := Hod F ψ b c (fr.base i) (d t).toAdd) ?_
      ⟨fun h => mem_hod_conj_idem (t := t) f0 (by simp [hd]) h fun g m => ?_, fun h => mem_hod_conj_idem (t := t⁻¹) f0 (by simp [hd, mul_inv_eq_one]) h fun g m => ?_⟩
    rotate_left
    iterate 2 simpa only [Subgroup.mem_comap, P.ofChar, P.twist, Pi.one_apply, dh_dec_mul_eq_dh_conj, and_true, mul_assoc, inv_inv, inv_mul_cancel_left, inv_mul_cancel, mul_one] using m
    have E := em_E ind m
    rw [tq, loc_E] at E
    have pl : fr.place i ∈ above p (B.P false) ↔ b := base_mem_above.trans (mem_P.trans E)
    have ty : ∀ s, s ∈ fr.typ i ↔ (P.Over _ s (d t).toAdd ↔ b = false) := fun s => (mem_type (b := b) ind (by rwa [tq, loc_E])).trans <| by
      have := ov m (s * t⁻¹)
      rw [← tq, ← mul_assoc, ← map_mul, inv_mul_cancel_right] at this
      rw [this]; simp [hd, mul_inv_eq_one]
    have ext : P.IsExt (Z.resDeg F.k F.v) (K.toSubgroup.comap (dh B (fr.base i))) := ⟨K.isOpen.preimage continuous_dh, fun g h => by
      simpa [hd] using (isExt ind lek m).2 (t * g * t⁻¹) (by simpa [dh_dec_mul_eq_dh_conj, mul_assoc] using h)⟩
    have ch : P.IsChar (K.toSubgroup.comap (dh B (fr.base i))) (fr.loc ψ i) :=
      ⟨fun a x b y => (congrArg ψ ((congrArg _ (map_mul (dh B _) a b)).trans (inK_mul x y))).trans (map_mul ψ _ _),
        (Units.continuous_val.comp ψ.continuous).comp_continuousOn cont_on⟩
    have z1 : (fun s => c (inK _ (decAt B (fr.base i) s))) ∈ P.Z1 (K.toSubgroup.comap (dh B (fr.base i))) (P.ofChar (fr.loc ψ i)) :=
      P.DeRhamPeriods₂.mem_cocycles_ofChar_iff.2 ⟨fun a x b y => (congrArg c ((congrArg _ (map_mul (dh B _) a b)).trans (inK_mul x y))).trans (z _ _), cc.comp_continuousOn cont_on⟩
    have w := hyp i
    cases b <;> simp only [Bool.false_eq_true, Bool.true_eq_false, iff_false, iff_true] at pl ty <;>
      simp only [Frame.sub, pl, ty, if_true, if_false, not_not, frame_H] at w ⊢
    · have k := fun r h => imExp_iff (h := h) r B.odd ext.1 ch f0 ext fun s => (w s).2 id
      exact ⟨fun h => (Submodule.span_le (p := hod false _ _ _)).2 (by exact fun h ⟨r, Ω, s, a⟩ => (k r h).2 (Submodule.subset_span ⟨s, Ω, a⟩)) h,
        fun h => Submodule.span_mono (by exact fun _ ⟨s, Ω, a⟩ => ⟨r, Ω, s, a⟩) ((k r _).1 h)⟩
    · have k := fun r => kerExpStar_iff r B.odd ext.1 ch f0 ext (fun s => (w s).1 trivial) z1
      exact ⟨fun h => (k r).2 (h.2 r), fun h => ⟨z1, fun r => (k r).1 h⟩⟩
  obtain ⟨e, he⟩ := fr.bij
  have off : ∀ x : 𝔾 p, toAbsoluteGalois p (x : _ ⧸ K.toSubgroup).out ∉ F.type τ ∧ B.inducedPlace (toAbsoluteGalois p (x : _ ⧸ K.toSubgroup).out) ∈ (Typ.flip F τ).conn ↔
      toAbsoluteGalois p x ∉ F.type τ ∧ (toAbsoluteGalois p x ∈ B.E ∨ ∃ s, B.loc 1 s * toAbsoluteGalois p x ∈ em F τ false) := fun x => by
    obtain ⟨k, h⟩ := QuotientGroup.mk_out_eq_mul K.toSubgroup x
    have m := lek k k.2
    simp only [h, map_mul, mem_conn ind, ← mul_assoc, mul_mem_embeddings_iff_of_mem_k m, mul_mem_cancel_right (F.le_E m)]
    exact and_congr_left' ((Typ.good_flip F ind).mul_mem _ _ m).not
  refine ⟨fun h b x m => ?_, fun h i => ?_⟩
  · obtain ⟨s, o⟩ : ∃ s, ∃ y : (Typ.flip F τ).Off K, y.1 = ↑(B.dec 1 s * x) := by
      have E := em_E ind m
      cases b
      · exact ⟨s₁, ⟨_, (off _).2 ⟨by rw [tq, mem_type ind ((loc_E _).trans E), ov m]; simpa, .inr ⟨s₁⁻¹, by rwa [← tq, map_inv, inv_mul_cancel_left]⟩⟩⟩, rfl⟩
      · exact ⟨1, ⟨_, (off x).2 ⟨by simp [mem_type ind E, m], .inl (E.2 rfl)⟩⟩, by simp⟩
    obtain ⟨i, o⟩ := e.surjective.exists.1 o
    obtain ⟨t, k, rfl⟩ : ∃ (t : _) (k : K.toSubgroup), B.dec 1 t * fr.base i * k.1⁻¹ = x :=
      ⟨s⁻¹ * fr.s i, ⟨_, QuotientGroup.eq.1 (o.symm.trans (he i))⟩, by simp [mul_assoc]⟩
    rw [map_mul, mul_mem_embeddings_iff_of_mem_k (lek _ (K.inv_mem k.2))] at m
    have H := (key i b t m).1 (h i)
    generalize B.dec 1 t * fr.base i = x at m H
    refine mem_hodge_of_map (sub_mem (Submodule.smul_mem _ (ψ k).1 H) (coboundaries_le_hodge f0 (isExt ind lek m) ⟨c k, fun _ _ => rfl⟩)) .id fun g hg => ?_
    simp only [Subgroup.mem_comap, ← cj_dh_eq_dh_mul_inv, conjHom_apply₃, P.DeRhamPeriods₂.ofChar_apply, Pi.sub_apply, Pi.smul_apply] at hg ⊢
    generalize dh B x g = y at hg ⊢
    lift y to K.toSubgroup using (mul_mem_cancel_left k.2).1 ((mul_mem_cancel_right (inv_mem k.2)).1 hg)
    rw [show k.1 * y * k.1⁻¹ = (k * y * k⁻¹).1 from rfl, inK_coe, inK_coe]
    have := z (k * y * k⁻¹) k
    rw [inv_mul_cancel_right, z] at this
    simp at this ⊢; linear_combination -this
  suffices ∃ b t, toAbsoluteGalois p (B.dec 1 t * fr.base i) ∈ em F τ b from let ⟨b, t, m⟩ := this; (key i b t m).2 (h _ _ m)
  obtain ⟨n, E | ⟨s, m⟩⟩ := (off (B.dec 1 (fr.s i) * fr.base i)).1 (by rw [← he]; exact (e i).2)
  · exact ⟨true, fr.s i, by_contra fun m => n ((mem_type (b := true) ind (iff_of_true E rfl)).2 (iff_of_false m nofun))⟩
  · exact ⟨false, s * fr.s i, by rwa [map_mul (B.dec 1), mul_assoc, tq]⟩

variable {π : (ν → Qp p) →ₗ[Qp p] Qp p} {v : ν → Qp p} {t : ν → 𝔾 p} (I : Ind L.toSubgroup K.toSubgroup (act V) (fun g => ψ (inK _ g)) π v t)
  (fixed : IsFixedField K.toSubgroup)
include I fixed

theorem exists_conj_dh_eq (x) : ∃ l ∈ L.toSubgroup, cj l (dh B (ofAbsGaloisRat p (toAbsoluteGalois p x))) = dh B x :=
  ⟨x⁻¹ * ofAbsGaloisRat p (toAbsoluteGalois p x), I.le (fixed _ (by simp)), by simp [cj_dh_eq_dh_mul_inv]⟩

attribute [-simp] Bool.cond_eq_ite Nat.factorization_def WithZero.inv_exp le_max_iff lt_max_iff lt_min_iff max_lt_iff min_le_iff min_lt_iff Set.image_insert_eq Function.Embedding.coe_trans iInf_of_isEmpty iSup_of_empty' Submodule.norm_coe Circle.norm_coe Associates.mk_eq_mk_iff_associated Associates.quot_mk_eq_mk Associates.quotient_mk_eq_mk TensorProduct.congr_symm Finsupp.ofSupportFinite_coe ENNReal.edist_eq_top_iff exteriorPower.finrank_eq Rat.padicValuation_cast ContinuousLinearMap.coe_le_coe_iff stdSimplex.add_eq_one List.tfae_cons_of_mem WeakPseudoEMetricSpace.edist_self in
theorem locCond_iff (ind : F.Induces τ) (lek : ∀ g ∈ L, toAbsoluteGalois p g ∈ F.k) {h : L.toSubgroup → ν → Qp p} (cc : Continuous h)
    (z : Coc L.toSubgroup (act V) fun g => h (inK _ g)) :
    (∀ g, LocCond F τ V g (h ∘ localElementInGaloisGroup B L g)) ↔ ∀ b x, toAbsoluteGalois p x ∈ em F τ b → Hod F ψ b (fun g => π (h (inK _ g))) x 0 := by
  have key : ∀ b, ∀ g ∈ em F τ b, h ∘ localElementInGaloisGroup B L g ∈ hod b (locGroup B L g) (P.ofMatrix (V ∘ localElementInGaloisGroup B L g)) (P.idem p (Z.resDeg F.k F.v) 0) ↔
      ∀ l ∈ L.toSubgroup, Hod F ψ b (fun g => π (h (inK _ g))) (ofAbsGaloisRat p g * l⁻¹) 0 := fun b g m => by
    rw [group_eq, localElementInGaloisGroup_eq]
    refine (I.mackey z (dh B (ofAbsGaloisRat p g)) (.hod b (em_over ind).1 (isExt (b := b) ind lek (by simpa using m)))
      (fun g => P.ofChar (fun _ => ψ (inK _ g)) 1) fun _ _ => P.DeRhamPeriods₂.ofChar_apply _ _).trans (forall₂_congr fun l _ => ?_)
    rw [cj_dh_eq_dh_mul_inv]
    constructor <;> exact fun k => mem_hodge_congr k fun s m => by simp only [inK_of_mem (Subgroup.mem_comap.1 m)]
  refine ⟨fun H b x m => ?_, fun H g => ?_⟩
  · simpa using (key b _ m).1 (by cases b; exacts [(H _).im m, (H _).ker m]) (x⁻¹ * ofAbsGaloisRat p (toAbsoluteGalois p x)) (I.le (fixed _ (by simp)))
  have k := fun b m => (key b g m).2 fun l hl => H b _ (by rw [map_mul, mul_mem_embeddings_iff_of_mem_k (lek _ (L.inv_mem hl))]; simpa using m)
  refine ⟨?_, k true, k false⟩
  rw [group_eq, localElementInGaloisGroup_eq]
  exact ⟨fun a x b y => (congrArg (fun g => h (inK _ g)) (map_mul _ a b)).trans (z _ x _ y), fun φ => (φ.continuous_on_pi.comp cc).comp_continuousOn cont_on⟩

theorem no_period (reg : Regular V S B) (x : 𝔾 p) :
    (x⁻¹ • B.place 1 ∈ above p (B.P false) → ¬ P.HasBePeriod (K.toSubgroup.comap (dh B x)) (P.ofChar (epsL / fun s => ψ (inK _ (dh B x s))))) ∧
    (x⁻¹ • B.place 1 ∉ above p (B.P false) → ¬ P.HasBePeriod (K.toSubgroup.comap (dh B x)) (P.ofChar fun s => ψ (inK _ (dh B x s)))) := by
  obtain ⟨l, m, e⟩ := exists_conj_dh_eq (B := B) I fixed x
  have s := I.summand (dh B (ofAbsGaloisRat p (toAbsoluteGalois p x))) m
  have a := reg.atP (toAbsoluteGalois p x); have b := reg.atPbar (toAbsoluteGalois p x)
  rw [e] at s; rw [group_eq, localElementInGaloisGroup_eq] at a b; rw [base_mem_above, mem_P]
  exact ⟨fun h => Summand.generic s (a (iff_of_true h rfl)), fun h => mt (Summand.period s) (b (iff_of_false h nofun))⟩

theorem reg_of (ind : F.Induces τ) (reg : Regular V S B) (fr : Frame (.flip F τ) K) {S'}
    (new : ∀ w ∈ S' \ S, ∃ g : K.toSubgroup, ↑g ∈ w.D ∧ ψ g ≠ 1) : Reg S' fr ψ := by
  have np := no_period I fixed reg
  have D : ∀ x s, dh B x s ∈ (x⁻¹ • B.place 1).D := fun x s => Place.mem_D_smul.2 (by simp [dh_eq_conj_dec, mul_assoc, B.dec_mem_D])
  have sub : above p (B.P false) ⊆ above p (Typ.flip F τ).conn := fun w ⟨v, m, h⟩ => ⟨v, (conn_eq ind).ge (.inl m), h⟩
  refine ⟨fun w m => ?_, fun w m => ?_, fun i => frame_H fr i ▸ (np _).1, fun i => frame_H fr i ▸ (np _).2⟩
  · by_cases s : w ∈ S; swap; exact new w ⟨m.1, s⟩
    by_contra! n
    by_cases hp : w ∈ pPlaces p
    · obtain ⟨x, rfl⟩ := exists_base B hp
      exact (np x).2 (fun h => m.2 (sub h)) (hasBePeriod_of_fixed one_ne_zero fun g h => by
        rw [P.DeRhamPeriods₂.ofChar_apply, inK_of_mem (Subgroup.mem_comap.1 h), n _ (D x g)]; simp)
    obtain ⟨u, u0, f, -⟩ := I.exists_fixed w.D L.one_mem fun g a b => by rw [inK_of_mem a, n _ (by simpa using b)]; rfl
    exact u0 ((reg.tame w ⟨s, hp⟩).le fun g h => by simpa [act, MatRep.lin_apply] using f g g.2 h)
  obtain ⟨x, rfl⟩ := exists_base B (conn_subset (sub m))
  by_contra! n
  refine (np x).1 m (hasBePeriod_of_fixed one_ne_zero fun g h => ?_)
  rw [P.DeRhamPeriods₂.ofChar_apply, mul_one, Units.val_eq_one, Pi.div_apply, div_eq_one, Units.ext_iff, inK_of_mem (Subgroup.mem_comap.1 h), n _ (D x g)]
  simp only [dh_eq_conj_dec, map_mul, map_inv, inv_mul_cancel_comm, B.eps_dec]; rfl

end ArtinSoluble.C.Mix.HolomorphicIdentity.Shapiro₂
