import Gln.GaussianModel.FiniteCovers.Square.Quotient
import Gln.GaussianModel.FiniteCovers.IsolatedValues.LowCostMarks
import Gln.GaussianModel.FiniteCovers.Probes.Basic

noncomputable section
namespace FiniteCoverTheory.Square
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Motives GaussianFoundations.Flag Set Entropy Isolation

variable {L : Lin} [World L] {Z Z' : Flow}

def copyGauss {C C' : Constants L} (G : Gauss C) (e : C = C') (π : Equiv.Perm Site) : Gauss C' :=
  have m := Map.isEmb_ofEmb (ι := Unit) (perm (L := L) π)
  have const {ι : Type} [Finite ι] {X : L.Sub ι} (h : C X) : C' (perm π X) := e ▸ C.ample.1.perm π h
  have on {ι : Type} [Finite ι] {X : L.Sub ι} {S} (h : On (G.site '' S) X) : On (G.site.trans π.toEmbedding '' S) (perm π X) :=
    On.mono (On.image h π) (image_comp ..).ge
  have gate (τ : Aut L) (y : L.SubspaceFlag) : Aut.copy π τ • y.map (.ofEmb (perm π)) = (τ • y).map (.ofEmb (perm π)) :=
    GaussianFoundations.Flag.ext fun _ => (Aut.perm_smul ..).symm
  { site := G.site.trans π.toEmbedding
    flag s := (G.flag s).map (.ofEmb (perm π))
    neg s := (G.neg s).map (.ofEmb (perm π))
    gate := (Aut.copy π).comp G.gate
    const_flag S k t := const (G.const_flag S k t)
    const_neg S k t := const (G.const_neg S k t)
    const_gate γ := by rw [MonoidHom.comp_apply, Aut.graph_copy]; exact const (G.const_gate γ)
    on_flag S k t := on (G.on_flag S k t)
    on_neg S k t := on (G.on_neg S k t)
    on_gate h := by rw [MonoidHom.comp_apply, Aut.graph_copy]; exact on (G.on_gate h)
    gate_flag γ S k := by rw [MonoidHom.comp_apply, gate, G.gate_flag]
    gate_smul_neg γ S k := by rw [MonoidHom.comp_apply, gate, G.gate_smul_neg]
    law_flag S k := by rw [m.law, G.law_flag]
    law_neg S k := by rw [m.law, G.law_neg]
    flag_add_neg S k := by rw [← m.map_add, G.flag_add_neg]
    joint_neg S _ _ h := by rw [m.joint, m.law, m.law, G.joint_neg S h]
    part S k k' := by
      obtain ⟨y, c, o, a, b, s, d⟩ := G.part S k k'
      rw [← image_univ] at o ⊢
      exact ⟨y.map (.ofEmb (perm π)), fun t => const (c t), fun t => on (o t), by rwa [m.law], by rwa [m.joint, m.law, m.law],
        by rw [← m.map_add, s], by rwa [m.d2]⟩ }

theorem exists_model_copy {C C' : Constants L} {G : Gauss C} {Ω : Type} (M : Model G Ω) (e : C = C') (π) :
    ∃ M' : Model (copyGauss G e π) Ω, ∀ {α : Type} (k : Ω → α),
      M'.flag k = (M.flag k).map (.ofEmb (perm π)) ∧ M'.neg k = (M.neg k).map (.ofEmb (perm π)) := by
  refine ⟨⟨M.lens, M.finitary⟩, fun k => ⟨by unfold Model.flag; rfl, ?_⟩⟩
  simp only [Model.neg, Model.total, Model.flag, (Map.isEmb_ofEmb _).map_add]
  split_ifs <;> rw [Flag.map_smul] <;> rfl

variable (f : Onto Z Z')

theorem stepwise_comp {α : Type*} {N : Z' → α} (n : Stepwise N) : Stepwise fun z => N (f z) :=
  ⟨n.finite.subset (range_comp_subset_range ..), (f.measurePreserving.quasiMeasurePreserving.ae n.ae).mono fun z => (f.hom.continuous.tendsto z).eventually⟩

def pullCoef (real : ∀ t, f (Z.real t) = Z'.real t) (F : Coef Z') : Coef Z := { F with
  M := F.M.comp f.hom.toMonoidHom
  continuous := F.continuous.comp f.hom.continuous
  M_real t := (congrArg F.M (real t)).trans (F.M_real t)
  pt i := Function.surjInv f.surjective (F.pt i)
  pos_pt i := by rw [← f.pos_hom, Function.surjInv_eq f.surjective, F.pos_pt]
  basis i := by rw [← F.basis i]; exact congrArg (fun z => (F.M z).mulVec F.v) (Function.surjInv_eq f.surjective _)
  central := F.central.elim fun H h => ⟨H.comap f.hom.toMonoidHom f.hom.continuous, fun g m z => by
    simpa only [MonoidHom.comp_apply, f.hom.toMonoidHom.map_mul, f.hom.toMonoidHom.map_inv] using h _ m (f.hom.toMonoidHom z)⟩ }

theorem strip_comp (h ξ ℓ : ℝ) : Probes.strip h ξ ℓ = (Probes.strip h ξ ℓ : Z' → ℝ) ∘ f := by
  rw [Probes.strip, ← funext f.pos_hom]; rfl

variable [Sheaves L] [Places L] {f} {P : Plane L Z} {P' : Plane L Z'}

theorem exists_near (e : Emb L L) {w : ℕ} (K : ∀ φ, IsProfile φ → e (P.K w (φ ∘ f)) = P'.K w φ) {ψ ψ'} (pull : ψ = ψ' ∘ f) (o : IsOpenProfile ψ')
    (m : mass ψ' < w) {y y' : Z' → L.SubspaceFlag} (c : CellIn P.IsSubspaceOfW y) (c' : CellIn P'.IsSubspaceOfW y') (same : ∀ z t, e (y z t) = y' z t)
    (x : GaussianFoundations.Flag (Jets (P.K w ψ))) : ∃ x', dist (cellFlag (P'.K w) ψ' y') x' ≤ dist (cellFlag (P.K w) ψ fun z => y (f z)) x ∧
      ∀ t, (x' t).1 = e (x t).1 ∧ rk (x' t) = rk (x t) := by
  subst pull
  have key {A B : L.Sub Unit} (h : Map.ofEmb e A = B) (a x : GaussianFoundations.Flag (Jets A)) (b : GaussianFoundations.Flag (Jets B)) (k : ∀ t, (b t).1 = e (a t).1) :
      ∃ x', dist b x' ≤ dist a x ∧ ∀ t, (x' t).1 = e (x t).1 ∧ rk (x' t) = rk (x t) := by
    subst h
    have s := (Map.isEmb_ofEmb (ι := Unit) e).toIsSpec
    obtain rfl : b = a.map (Jets.map s A) := GaussianFoundations.Flag.ext fun t => Jets.ext (k t)
    exact ⟨_, (Jets.isSpec_map s A).dist_le a x, fun _ => ⟨rfl, (Jets.isSpec_map s A).rk_eq _⟩⟩
  refine key (K _ o.profile) _ _ _ fun t => ?_
  have a := P.fibred (f.isOpenProfile o) ((f.mass_comp o.2.measurable).trans_lt m)
  have b := P'.fibred o m
  have n := stepwise_comp f c.stepwise
  have p := c.stepwise.isPartition ψ'
  have ae := f.measurePreserving.quasiMeasurePreserving.ae p.ae
  have q : IsPartition (ψ' ∘ f) c.stepwise.finite.toFinset fun i => f ⁻¹' cellOf y i := ⟨fun i => (p.isOpen i).preimage f.hom.continuous,
    fun _ i _ j ne => (p.disjoint i j ne).preimage _, ae⟩
  rw [b.val_cellFlag c', a.val_cellFlag ⟨n, fun _ => c.isIn _⟩,
    b.cellwise_eq_glue (X := fun i => e (i t)) (c'.stepwise.comp (· t)) (c'.isIn · t) p fun i _ z h _ => by rw [← same, eq_of_mem_cellOf h],
    a.cellwise_eq_glue (X := fun i => i t) (n.comp (· t)) (fun _ => c.isIn _ t) q fun i _ z h _ => by rw [eq_of_mem_cellOf (f := y) h]]
  have cell i : e (P.K w ((f ⁻¹' cellOf y i).indicator (ψ' ∘ f))) = P'.K w ((cellOf y i).indicator ψ') := by
    rw [← K _ (b.restrict (p.isOpen i)).profile.profile]
    exact congrArg (fun φ => e (P.K w φ)) (funext fun _ => indicator_comp_right _)
  simp only [glue, Hom.map_finsetInf, Hom.map_sup, cell]

theorem _root_.FiniteCoverTheory.Plane.Covers.legsAreBounded_of_covers (h : P.Covers P' f) (real : ∀ t, f (Z.real t) = Z'.real t) (cheap : LegsAreBounded P) :
    LegsAreBounded P' := by
  intro G F off poly
  obtain ⟨π, dis, emb⟩ := h.exists_emb G.countable_sites off
  obtain ⟨C, cheap⟩ := cheap (copyGauss G h.const π) (pullCoef f real F) (dis.mono_left (range_comp π G.site).le)
    (poly.imp fun _ k u i j => .trans (congrArg (fun z => (F.M z i j : ℂ)) (h.ι u).symm) (k u i j))
  refine ⟨C, fun n Q r hn hQ round => ?_⟩
  have lift z : (pullCoef f real F).M (Function.surjInv f.surjective z) = F.M z ∧
      (pullCoef f real F).M (Function.surjInv f.surjective z)⁻¹ = F.M z⁻¹ :=
    ⟨congrArg F.M (Function.surjInv_eq f.surjective z), congrArg F.M ((map_inv f.hom _).trans (congrArg _ (Function.surjInv_eq f.surjective z)))⟩
  obtain ⟨marks, tests⟩ := cheap (r := fun z => Function.surjInv f.surjective (r (f z))) hn hQ
    ⟨(stepwise_comp f round.stepwise).comp _, fun {z} l i j => by
      have := round.near (z := f z) (by rwa [f.pos_hom]) i j
      rw [← map_inv] at this
      rw [(lift _).1, (lift _).2]; exact this⟩
  have near {y : Z' → L.SubspaceFlag} (on : ∀ z, (y z).In (On G.sites ·)) (s : ℝ) {y₀ : Z → L.SubspaceFlag} (e : ∀ z, y₀ z = s • (y (r (f z))).map (.ofEmb (perm π)))
      {w : ℕ} {a ξ ℓ : ℝ} (p : 0 ≤ a) (q : 0 ≤ ℓ) (l : a * ℓ < w) (x) :
      ∃ x', dist (cellFlag (P'.K w) (Probes.strip a ξ ℓ) fun z => s • y (r z)) x' ≤ dist (cellFlag (P.K w) (Probes.strip a ξ ℓ) y₀) x ∧
        ∀ t, Bdl (x t).1 → Bdl (x' t).1 ∧ ht (x' t).1 = ht (x t).1 ∧ rk (x' t) = rk (x t) := by
    obtain ⟨φ, bdl, K, fix⟩ := emb w (Nat.cast_pos.1 ((mul_nonneg p q).trans_lt l))
    replace on z := (on (r z)).smul (isLat_class _) s
    simp only [funext e, ← Flag.map_smul]
    refine (exists_near φ K (strip_comp f a ξ ℓ) (Crossings.isOpenProfile_band p) ((Crossings.mass_intervalSlab (by linarith)).trans_lt (by linarith))
      (y := fun z => (s • y (r z)).map (.ofEmb (perm π))) (y' := fun z => s • y (r z))
      ⟨round.stepwise.comp fun z => (s • y z).map (.ofEmb (perm π)), fun z t => On.compl (On.image (on z t) π) dis.symm⟩
      ⟨round.stepwise.comp fun z => s • y z, fun z t => On.compl (on z t) off.symm⟩ (fun z t => fix _ (on z t)) x).imp fun x' k => ⟨k.1, fun t b => ?_⟩
    rw [(k.2 t).1]; exact ⟨(bdl _ b).1, (bdl _ b).2, (k.2 t).2⟩
  have pos : 0 ≤ Q⁻¹ := by positivity
  refine ⟨fun M k a b c w h₀ ξ ℓ B => ?_, fun u M ξ a b c w h₀ ℓ hw hh hℓ => ?_⟩ <;> obtain ⟨M', e⟩ := exists_model_copy M h.const π
  · obtain ⟨x, d, bdl⟩ := marks M' a b c B
    obtain ⟨x', d', s⟩ := near (y := fun z => M.flag (k.var (F.form z))) (fun _ => M.on_flag _) (√k.bits)⁻¹
      (y₀ := fun z => (√k.bits)⁻¹ • M'.flag (k.var ((pullCoef f real F).form (Function.surjInv f.surjective (r (f z))))))
      (fun z => by rw [← (e _).1, Coef.form, (lift _).2]; rfl) (pos.trans B.thick.1) (pos.trans B.length.1) (by linarith [B.width.1]) x
    exact ⟨x', d'.trans d, fun t => have s := s t (bdl t).1; ⟨s.1, s.2.1 ▸ (bdl t).2⟩⟩
  · obtain ⟨x, d, bdl⟩ := tests M' a b c hw hh hℓ
    have one : h₀ ≤ 1 := hh.2.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))
    obtain ⟨x', d', s⟩ := near (y := fun z => M.neg (u.var (F.dir z))) (fun _ => M.on_neg _) (√u.bits)⁻¹
      (y₀ := fun z => (√u.bits)⁻¹ • M'.neg (u.var ((pullCoef f real F).dir (Function.surjInv f.surjective (r (f z))))))
      (fun z => by rw [← (e _).2, Coef.dir, (lift _).1]; rfl) hh.1.le (pos.trans hℓ.1) (by nlinarith [hw.1, hℓ.2, hh.1]) x
    refine ⟨x', d'.trans d, fun t => ?_⟩
    obtain ⟨b, e, e'⟩ := s t (bdl t).1
    rw [e, e', ← f.comass_comp (ψ := Probes.strip h₀ ξ ℓ) (Crossings.isOpenProfile_band hh.1.le).2.measurable, ← strip_comp]
    exact ⟨b, (bdl t).2⟩

end FiniteCoverTheory.Square
