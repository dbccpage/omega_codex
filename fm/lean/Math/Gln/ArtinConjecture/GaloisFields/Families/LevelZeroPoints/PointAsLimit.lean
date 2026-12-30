import Gln.ArtinConjecture.GaloisFields.Families.LevelZeroPoints.PointBelow
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f7_72
open ArtinGalois.Fam
open DworkFamily.St (Ql AbsGaloisRat)
variable {B : Base} {D : Datum B} {c : Coef B}

section
variable {L V : Type} [Field L] [AddCommGroup V] [Module L V]

theorem two_eig {A : Module.End L V} {F : Submodule L V} (hF : ∀ v ∈ F, A v ∈ F) {a b : L} (hab : a ≠ b) :
    ∀ (k l : ℕ) (x : V), ((A - a • 1) ^ k) x ∈ F → ((A - b • 1) ^ l) x ∈ F → x ∈ F := by
  intro k
  induction k with
  | zero => intro l x hx _; simpa using hx
  | succ k ih =>
    intro l x hk hl
    rw [pow_succ, Module.End.mul_apply] at hk
    have hFb : ∀ v ∈ F, (A - b • 1) v ∈ F := fun v hv => by simpa using sub_mem (hF v hv) (F.smul_mem b hv)
    have hz : (A - a • 1) x ∈ F := ih l _ hk (by
      have e : ((A - b • 1) ^ l) ((A - a • 1) x) = (A - a • 1) (((A - b • 1) ^ l) x) :=
        (LinearMap.congr_fun (((((Commute.refl A).sub_left ((Commute.one_left A).smul_left b)).sub_right
          ((Commute.one_right (A - b • 1)).smul_right a)).pow_left l)).eq x)
      rw [e]
      simpa using sub_mem (hF _ hl) (F.smul_mem a hl))
    have key : ∀ j : ℕ, ((A - b • 1) ^ j) x - (a - b) ^ j • x ∈ F := by
      intro j
      induction j with
      | zero => simp
      | succ j ihj =>
        have h1 : (A - b • 1) (((A - b • 1) ^ j) x - (a - b) ^ j • x) + (a - b) ^ j • (A - a • 1) x ∈ F :=
          add_mem (hFb _ ihj) (F.smul_mem _ hz)
        convert h1 using 1
        rw [pow_succ', pow_succ, mul_smul, Module.End.mul_apply, map_sub, map_smul]
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
        module
    have h2 : (a - b) ^ l • x ∈ F := by simpa using sub_mem hl (key l)
    exact (F.smul_mem_iff (pow_ne_zero _ (sub_ne_zero.2 hab))).1 h2
end

variable {H : Type} {C : Cx D c H} {f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p} {i : ℕ} {y : bT D c →+* Ql B.p}
  {g : AbstractLevelHeckeAlgebra D c 0 →+* Ql B.p} {ι : (Fin (rankAtPoint y fun n => C.rk n i) → Ql B.p) →ₗ[Ql B.p] (Fin (C.rk 0 i) → Ql B.p)}

abbrev seq (g : AbstractLevelHeckeAlgebra D c 0 →+* Ql B.p) (t : bT D c) : ℕ → Ql B.p := fun n => g (psi n (t.at n))

theorem lim_exists (hR : ∀ i, Bdd fun n => C.rk n i) (hem : IsLevelZeroEmbedding y f0 C.rk C.d C.opT i ι) {x} (hx : x ∈ C.CyclesAtPoint y i)
    (hne : classMapComp C f0 i ι x ≠ 0) (he : ∀ t, Phi C f0 i t (classMapComp C f0 i ι x) = g t • classMapComp C f0 i ι x) (t : bT D c) :
    ∃ e, Tendsto (seq g t) NatHyperfilter₂ (𝓝 e) := by
  obtain ⟨e, h, -⟩ := exists_limit_classMapComp_sub_smul_mem hem hR ⊥ hx (fun h => hne ((Submodule.mem_bot _).1 h)) t (seq g t)
    (fun n => by rw [he]; exact (Submodule.mem_bot _).2 (sub_self _))
  exact ⟨e, h⟩

theorem ge_lim (hR : ∀ i, Bdd fun n => C.rk n i) (hem : IsLevelZeroEmbedding y f0 C.rk C.d C.opT i ι)
    (hex : ∀ t, ∃ e, Tendsto (seq g t) NatHyperfilter₂ (𝓝 e)) {x} (hx : x ∈ C.CyclesAtPoint y i)
    (hg : classMapComp C f0 i ι x ∈ jointGenEigenspace (fun t => Phi C f0 i t) g) (t : bT D c) {e : Ql B.p} (he : Tendsto (seq g t) NatHyperfilter₂ (𝓝 e)) :
    ∃ k : ℕ, ((matrixFamilyAtPoint y fun n => C.opT n (t.at n) i) - e • 1) ^ k *ᵥ x ∈ C.Bc y i := by
  set p : Submodule (Ql B.p) (LevelZeroCohomology C f0 i) → Prop := fun F => Stab (fun t => Phi C f0 i t) F ∧
    ∀ x ∈ C.CyclesAtPoint y i, classMapComp C f0 i ι x ∈ F → ∀ (t : bT D c) (e : Ql B.p), Tendsto (seq g t) NatHyperfilter₂ (𝓝 e) →
      ∃ k : ℕ, ((matrixFamilyAtPoint y fun n => C.opT n (t.at n) i) - e • 1) ^ k *ᵥ x ∈ C.Bc y i
  have hp : p (jointGenEigenspace (fun t => Phi C f0 i t) g) := by
    refine filt (fun t => Phi C f0 i t) (fun s t => Phi_comm C f0 i s t) g
      (fun t v hv => map_mem_jointGenEigenspace _ (fun s => Phi_comm C f0 i s t) v hv) le_rfl ?_ ?_
    · exact ⟨fun t v hv => by simp [(Submodule.mem_bot _).1 hv], fun x hx h t e _ =>
        ⟨0, by simpa using ((pres_classMapComp hem hR).ker x hx).1 ((Submodule.mem_bot _).1 h)⟩⟩
    · rintro F v - - hv ⟨hF, ih⟩
      refine ⟨fun t w hw => ?_, fun x hx hw t e he => ?_⟩
      · obtain ⟨f, hf, u, hu, rfl⟩ := Submodule.mem_sup.1 hw
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hu
        refine Submodule.mem_sup.2 ⟨Phi C f0 i t f + a • (Phi C f0 i t v - g t • v), add_mem (hF t f hf) (F.smul_mem a (hv t)),
          (a * g t) • v, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v), ?_⟩
        simp only [map_add, map_smul]
        module
      by_cases hxF : classMapComp C f0 i ι x ∈ F
      · exact ih x hx hxF t e he
      obtain ⟨f, hf, u, hu, e1⟩ := Submodule.mem_sup.1 hw
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hu
      obtain ⟨e', he', hmem⟩ := exists_limit_classMapComp_sub_smul_mem hem hR F hx hxF t (seq g t) (fun n => by
        have h1 := sub_mem (add_mem (hF (psi n (t.at n)) f hf) (F.smul_mem a (hv (psi n (t.at n))))) (F.smul_mem (seq g t n) hf)
        convert h1 using 1
        rw [← e1]
        simp only [map_add, map_smul]
        module)
      obtain rfl := tendsto_nhds_unique he' he
      have hz := matY_mulVec_mem_Zy y hR (fun n => C.opT n (t.at n)) (fun n => C.opT_isChain n _) i hx
      have e2 : ((matrixFamilyAtPoint y fun n => C.opT n (t.at n) i) - e' • 1) *ᵥ x = (matrixFamilyAtPoint y fun n => C.opT n (t.at n) i) *ᵥ x - e' • x := by
        rw [sub_mulVec, smul_mulVec, one_mulVec]
      obtain ⟨k, hk⟩ := ih _ (show ((matrixFamilyAtPoint y fun n => C.opT n (t.at n) i) - e' • 1) *ᵥ x ∈ C.CyclesAtPoint y i from
        e2 ▸ sub_mem hz (Submodule.smul_mem _ _ hx)) (by rw [e2, map_sub, map_smul]; exact hmem) t e' he
      exact ⟨k + 1, by rw [pow_succ, ← mulVec_mulVec]; exact hk⟩
  exact hp.2 x hx hg t e he

theorem val_lim (hR : ∀ i, Bdd fun n => C.rk n i) (hem : IsLevelZeroEmbedding y f0 C.rk C.d C.opT i ι)
    (hex : ∀ t, ∃ e, Tendsto (seq g t) NatHyperfilter₂ (𝓝 e)) {x} (hx : x ∈ C.GeneralizedEigenvectorsAtPoint y i) (hB : x ∉ C.Bc y i)
    (hg : classMapComp C f0 i ι x ∈ jointGenEigenspace (fun t => Phi C f0 i t) g) (t : bT D c) : Tendsto (seq g t) NatHyperfilter₂ (𝓝 (y t)) := by
  obtain ⟨e, he⟩ := hex t
  obtain ⟨k, hk⟩ := ge_lim hR hem hex hx.1 hg t he
  obtain ⟨l, hl⟩ := hx.2 t
  by_cases h : e = y t
  · exact h ▸ he
  refine absurd ?_ hB
  have e' : ∀ (M : Matrix (Fin (rankAtPoint y fun n => C.rk n i)) (Fin (rankAtPoint y fun n => C.rk n i)) (Ql B.p)) (a : Ql B.p) (k : ℕ) v,
      ((M.mulVecLin - a • 1) ^ k) v = (M - a • 1) ^ k *ᵥ v := fun M a k => by
    induction k with
    | zero => intro v; simp
    | succ k ih =>
      intro v
      rw [pow_succ, pow_succ, Module.End.mul_apply, ih, ← mulVec_mulVec]
      simp [sub_mulVec, smul_mulVec]
  refine two_eig (A := (matrixFamilyAtPoint y fun n => C.opT n (t.at n) i).mulVecLin) (F := C.Bc y i)
    (fun v hv => ?_) h k l x ?_ ?_
  · exact By_stab y hR (fun n => C.opT n (t.at n)) (fun n => C.opT_isChain n _) i hv
  · rw [e']; exact hk
  · rw [e']; exact hl

theorem ge_eq (hR : ∀ i, Bdd fun n => C.rk n i) (hem : IsLevelZeroEmbedding y f0 C.rk C.d C.opT i ι)
    (hg0 : g.comp (algebraMap (LevelWeightDiamondAlgebra D c 0) (AbstractLevelHeckeAlgebra D c 0)) = f0)
    (hgT : ∀ (w : PlaceOutsideLevel D 0) (j : ℕ), 0 < j → j ≤ D.N → g (T D c 0 w j) = eigensystemAtPoint y w.1 j)
    (hlim : ∀ t, Tendsto (seq g t) NatHyperfilter₂ (𝓝 (y t))) (x) :
    x ∈ C.GeneralizedEigenvectorsAtPoint y i ↔ x ∈ C.CyclesAtPoint y i ∧ classMapComp C f0 i ι x ∈ jointGenEigenspace (fun t => Phi C f0 i t) g :=
  ⟨fun hx => ⟨hx.1, sys_le hg0 hgT (sys_pow hR hem hx)⟩,
   fun ⟨hx, h⟩ => ⟨hx, fun t => ge_lim hR hem (fun t => ⟨_, hlim t⟩) hx h t (hlim t)⟩⟩

theorem inv_lim {g' : AbsGaloisRat} (hK : GalK D g') (hlim : ∀ t, Tendsto (seq g t) NatHyperfilter₂ (𝓝 (y t))) (h0 : InvAt g' (pt0 g)) :
    InvAt g' y := by
  have key : ∀ Q : MvPolynomial (Gen D 0) (LevelWeightDiamondAlgebra D c 0), g (AbstractLevelHeckeAlgebra.mk D c (galoisActionFreeHeckeAlgebra 0 g' Q)) = g (AbstractLevelHeckeAlgebra.mk D c Q) := fun Q => by
    have h := h0 (show ∀ n, AbstractLevelHeckeAlgebra D c n from Function.update (fun n => (0 : AbstractLevelHeckeAlgebra D c n)) 0 (AbstractLevelHeckeAlgebra.mk D c Q))
      (show ∀ n, AbstractLevelHeckeAlgebra D c n from Function.update (fun n => (0 : AbstractLevelHeckeAlgebra D c n)) 0 (AbstractLevelHeckeAlgebra.mk D c (galoisActionFreeHeckeAlgebra 0 g' Q))) fun n => by
      rcases eq_or_ne n 0 with rfl | hn
      · exact ⟨Q, by simp [bT.at], by simp [bT.at]⟩
      · exact ⟨0, by simp [bT.at, hn]; exact map_zero (Ideal.Quotient.mk (heckeRelationIdeal D c n)),
          by simp [bT.at, hn]; exact map_zero (Ideal.Quotient.mk (heckeRelationIdeal D c n))⟩
    have e1 : ∀ z : AbstractLevelHeckeAlgebra D c 0, pt0 g (show ∀ n, AbstractLevelHeckeAlgebra D c n from Function.update (fun n => (0 : AbstractLevelHeckeAlgebra D c n)) 0 z) = g z :=
      fun z => congrArg (⇑g) (show Function.update (fun n => (0 : AbstractLevelHeckeAlgebra D c n)) 0 z 0 = z from Function.update_self ..)
    rwa [e1, e1] at h
  have hXT : ∀ (n : ℕ) (w : PlaceOutsideLevel D n) (j : ℕ), mvPolynomialToLevelZero (c := c) n (HeckeGenerator n (mvF g' w.1) j) = HeckeGenerator 0 (mvF g' w.1) j ∧
      mvPolynomialToLevelZero (c := c) n (InverseCentralHeckeGenerator n (mvF g' w.1)) = InverseCentralHeckeGenerator 0 (mvF g' w.1) := fun n w j => by
    have h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) (mvF g' w.1) := fun e => w.2 ((mv_in hK (mvF_spec w.1) _).1 e)
    simp only [HeckeGenerator, InverseCentralHeckeGenerator, dif_pos h, dif_pos (g0 h)]
    refine ⟨?_, by simp [mvPolynomialToLevelZero]⟩
    split_ifs <;> simp [mvPolynomialToLevelZero]
  intro t t' hrel
  refine tendsto_nhds_unique (hlim t') ((hlim t).congr fun n => ?_)
  obtain ⟨P, hP, hP'⟩ := hrel n
  simp only [seq, ← hP, ← hP', psi_mk]
  have e : ((g.comp (Ideal.Quotient.mk (heckeRelationIdeal D c 0))).comp (mvPolynomialToLevelZero n)).comp
      (galoisActionFreeHeckeAlgebra n g' : MvPolynomial (Gen D n) (LevelWeightDiamondAlgebra D c n) →ₐ[LevelWeightDiamondAlgebra D c n] MvPolynomial (Gen D n) (LevelWeightDiamondAlgebra D c n)).toRingHom =
      (g.comp (Ideal.Quotient.mk (heckeRelationIdeal D c 0))).comp (mvPolynomialToLevelZero n) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_
    · simp [galoisActionFreeHeckeAlgebra, mvPolynomialToLevelZero]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rcases x with ⟨w, j⟩ | w
      · refine Eq.trans ?_ ((key (MvPolynomial.X (Sum.inl (⟨w.1, g0 w.2⟩, j)))).trans (by simp [mvPolynomialToLevelZero, AbstractLevelHeckeAlgebra.mk]; rfl))
        simp only [galoisActionFreeHeckeAlgebra, MvPolynomial.aeval_X]
        split_ifs <;> simp [(hXT n w _).1, (hXT n w 0).2, AbstractLevelHeckeAlgebra.mk] <;> first | rfl | exact (map_mul g _ _).symm
      · refine Eq.trans ?_ ((key (MvPolynomial.X (Sum.inr ⟨w.1, g0 w.2⟩))).trans (by simp [mvPolynomialToLevelZero, AbstractLevelHeckeAlgebra.mk]; rfl))
        simp only [galoisActionFreeHeckeAlgebra, MvPolynomial.aeval_X]
        split_ifs <;> simp [(hXT n w _).1, (hXT n w 0).2, AbstractLevelHeckeAlgebra.mk] <;> first | rfl | exact (map_mul g _ _).symm
  exact (RingHom.congr_fun e P).symm

end ArtinGaloisProofs.f7_72
