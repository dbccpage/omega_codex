import Gln.ArtinConjecture.GaloisFields.Families.LevelZeroPoints.PointAsLimit
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f7_72
open ArtinGalois.Fam
open DworkFamily.St (Ql AbsGaloisRat)
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} {C : Cx D c H}

structure Setup (C : Cx D c H) (χ : Arith D) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (y : bT D c →+* Ql B.p)
    (g : AbstractLevelHeckeAlgebra D c 0 →+* Ql B.p) : Prop where
  hH : C.FamilyComplexHypotheses
  hδ : χ.δ = 1
  hμ : IsOfFinOrder χ.μ
  hf0 : EvS χ 0 f0
  hy : LiesOverCharacter χ y
  ho : C.OccursInDegree D.β y
  hg0 : g.comp (algebraMap (LevelWeightDiamondAlgebra D c 0) (AbstractLevelHeckeAlgebra D c 0)) = f0
  hgT : ∀ (w : PlaceOutsideLevel D 0) (j : ℕ), 0 < j → j ≤ D.N → g (T D c 0 w j) = eigensystemAtPoint y w.1 j
  irr : C.IsHeckeIrreducibleCohomology (g.comp (prT D c 0)) D.β

variable {χ : Arith D} {f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p} {y : bT D c →+* Ql B.p} {g : AbstractLevelHeckeAlgebra D c 0 →+* Ql B.p}

theorem Setup.exists_classMapComp_mem_jointGenEigenspace (s : Setup C χ f0 y g) {ι} (hem : IsLevelZeroEmbedding y f0 C.rk C.d C.opT D.β ι) :
    ∃ x ∈ C.GeneralizedEigenvectorsAtPoint y D.β, x ∉ C.Bc y D.β ∧ classMapComp C f0 D.β ι x ∈ jointGenEigenspace (fun t => Phi C f0 D.β t) g ∧ classMapComp C f0 D.β ι x ≠ 0 := by
  obtain ⟨x, hx, hB⟩ := s.ho
  exact ⟨x, hx, hB, sys_le s.hg0 s.hgT (sys_pow (bdd s.hH) hem hx),
    fun e => hB (((pres_classMapComp hem (bdd s.hH)).ker x hx.1).1 e)⟩

theorem Setup.onto (s : Setup C χ f0 y g) {ι} (hem : IsLevelZeroEmbedding y f0 C.rk C.d C.opT D.β ι)
    (hh : ∀ (h : H), ∀ x ∈ C.CyclesAtPoint y D.β, ι (C.hY y h D.β *ᵥ x) - (C.opH 0 h D.β).map f0 *ᵥ ι x ∈ B0 f0 C.rk C.d D.β) :
    ∀ w ∈ jointGenEigenspace (fun t => Phi C f0 D.β t) g, ∃ x ∈ C.CyclesAtPoint y D.β, classMapComp C f0 D.β ι x = w := by
  intro w hw
  let Rg : Submodule (Ql B.p) (LevelZeroCohomology C f0 D.β) := (C.CyclesAtPoint y D.β).map (classMapComp C f0 D.β ι)
  let G := jointGenEigenspace (fun t => Phi C f0 D.β t) g
  let W : Submodule (Ql B.p) (Fin (rankAtPoint (pt0 g) fun n => C.rk n D.β) → Ql B.p) :=
    C.CyclesAtPoint (pt0 g) D.β ⊓ (G ⊓ Rg).comap (kap C f0 D.β g)
  have P0 := kap_pres (C := C) (i := D.β) s.hg0
  obtain ⟨x1, hx1, -, hx1g, hx1n⟩ := s.exists_classMapComp_mem_jointGenEigenspace hem
  obtain ⟨z, hz, hzw⟩ := kap_surj (C := C) (i := D.β) s.hg0 w
  obtain ⟨z1, hz1, hzw1⟩ := kap_surj (C := C) (i := D.β) s.hg0 (classMapComp C f0 D.β ι x1)
  have h1 := s.irr W (fun x hx => ⟨P0.le hx, by
      show kap C f0 D.β g x ∈ G ⊓ Rg
      rw [(P0.ker x (P0.le hx)).2 hx]; exact zero_mem _⟩)
    (fun x hx => (kap_GE s.hg0 x).2 ⟨hx.1, hx.2.1⟩) fun h x hx => by
      obtain ⟨h2, h3⟩ := kap_acts (C := C) (i := D.β) s.hg0 (fun n => C.opH n h) (C.opHc 0 h) x hx.1
      refine ⟨h2, ?_⟩
      show kap C f0 D.β g _ ∈ G ⊓ Rg
      refine Eq.mpr (congrArg (· ∈ G ⊓ Rg) h3) ?_
      obtain ⟨-, hxG, x', hx', e⟩ := hx
      refine ⟨map_mem_jointGenEigenspace _ (fun t => commute_phi_opQ_opH C f0 D.β h t) _ hxG, ?_⟩
      obtain ⟨h4, h5⟩ := acts_classMapComp hem (bdd s.hH) (fun n => C.opH n h) (fun n => C.opHc n h) (hh h) x' hx'
      exact ⟨_, h4, h5.trans (congrArg _ e)⟩
  rcases h1 with h1 | h1
  · refine absurd ?_ hx1n
    rw [← hzw1]
    refine (P0.ker z1 hz1).2 (h1 z1 ⟨hz1, ?_⟩)
    show kap C f0 D.β g z1 ∈ G ⊓ Rg
    rw [hzw1]; exact ⟨hx1g, x1, hx1.1, rfl⟩
  · obtain ⟨-, -, x, hx, e⟩ := h1 z ((kap_GE s.hg0 z).2 ⟨hz, by rw [hzw]; exact hw⟩)
    exact ⟨x, hx, e.trans hzw⟩

theorem Setup.lim (s : Setup C χ f0 y g) (t : bT D c) : Tendsto (seq g t) NatHyperfilter₂ (𝓝 (y t)) := by
  obtain ⟨ι, hem, hh, -⟩ := s.hH.lvl0 χ f0 y s.hμ s.hδ s.hf0 s.hy D.β
  obtain ⟨x, hx, hB, hxg, hxn⟩ := s.exists_classMapComp_mem_jointGenEigenspace hem
  have hbot : Stab (fun t => Phi C f0 D.β t) ⊥ := fun t v hv => by simp [(Submodule.mem_bot _).1 hv]
  obtain ⟨v, hvG, hv0, e, he⟩ := joint (fun t => Phi C f0 D.β t) (fun s t => Phi_comm C f0 D.β s t)
    (bot_lt_iff_ne_bot.2 ((Submodule.ne_bot_iff _).2 ⟨_, hxg, hxn⟩)) hbot
    (fun t v hv => map_mem_jointGenEigenspace _ (fun s => Phi_comm C f0 D.β s t) v hv)
  obtain ⟨x', hx', rfl⟩ := s.onto hem hh v hvG
  refine val_lim (bdd s.hH) hem ?_ hx hB hxg t
  refine lim_exists (bdd s.hH) hem hx' (fun h => hv0 ((Submodule.mem_bot _).2 h)) fun t => ?_
  obtain ⟨k, hk⟩ := mem_jointGenEigenspace.1 hvG t
  rw [← eig_eq (fun u hu => hbot t u hu) hv0 (he t) hk]
  exact sub_eq_zero.1 ((Submodule.mem_bot _).1 (he t))

theorem Setup.ge (s : Setup C χ f0 y g) {i} {ι} (hem : IsLevelZeroEmbedding y f0 C.rk C.d C.opT i ι) (x) :
    x ∈ C.GeneralizedEigenvectorsAtPoint y i ↔ x ∈ C.CyclesAtPoint y i ∧ classMapComp C f0 i ι x ∈ jointGenEigenspace (fun t => Phi C f0 i t) g :=
  ge_eq (bdd s.hH) hem s.hg0 s.hgT s.lim x

theorem Setup.simple (s : Setup C χ f0 y g) (h0 : C.Simple D.β (g.comp (prT D c 0))) : C.Simple D.β y := by
  obtain ⟨hlow, -, hspan⟩ := h0
  refine ⟨fun i hi ho => hlow i hi ?_, s.ho, ?_⟩
  · obtain ⟨ι, hem, -, -⟩ := s.hH.lvl0 χ f0 y s.hμ s.hδ s.hf0 s.hy i
    obtain ⟨x, hx, hB⟩ := ho
    exact (occ_iff_genE_ne_bot s.hg0).2 ((Submodule.ne_bot_iff _).2
      ⟨_, ((s.ge hem x).1 hx).2, fun e => hB (((pres_classMapComp hem (bdd s.hH)).ker x hx.1).1 e)⟩)
  obtain ⟨ι, hem, hh, -⟩ := s.hH.lvl0 χ f0 y s.hμ s.hδ s.hf0 s.hy D.β
  exact span_transfer (pres_classMapComp hem (bdd s.hH)) (kap_pres s.hg0) (s.ge hem) (kap_GE s.hg0) (s.onto hem hh)
    (fun w _ => kap_surj s.hg0 w) (fun h => C.hY y h D.β) (fun h => C.hY (g.comp (prT D c 0)) h D.β)
    (fun h => Rel.of_acts (acts_classMapComp hem (bdd s.hH) (fun n => C.opH n h) (fun n => C.opHc n h) (hh h))
      (kap_acts s.hg0 (fun n => C.opH n h) (C.opHc 0 h))) hspan

theorem Setup.unobstructed_of_levelZero (s : Setup C χ f0 y g) (h0 : C.IsUnobstructed₂ D.β (g.comp (prT D c 0))) : C.IsUnobstructed₂ D.β y := by
  obtain ⟨hs, hinv, P, h1, h2⟩ := h0
  refine ⟨s.simple hs, fun g' hg' => inv_lim hg' s.lim (hinv g' hg'), P, ?_⟩
  have rel : ∀ i, ∃ ι, IsLevelZeroEmbedding y f0 C.rk C.d C.opT i ι ∧ Rel (C.CyclesAtPoint y i) (classMapComp C f0 i ι) (C.CyclesAtPoint (pt0 g) i) (kap C f0 i g)
      (FreeAlgebra.lift (Ql B.p) (Sum.elim (fun h => C.hY y h i) fun γ : {g' // GalK D g'} => C.galoisMatrixAtPoint y γ.1 i) P)
      (FreeAlgebra.lift (Ql B.p) (Sum.elim (fun h => C.hY (pt0 g) h i) fun γ : {g' // GalK D g'} => C.galoisMatrixAtPoint (pt0 g) γ.1 i) P) := by
    intro i
    obtain ⟨ι, hem, hh, hgg⟩ := s.hH.lvl0 χ f0 y s.hμ s.hδ s.hf0 s.hy i
    refine ⟨ι, hem, Rel.lift (fun a => ?_) P⟩
    rcases a with h | γ
    · exact Rel.of_acts (acts_classMapComp hem (bdd s.hH) (fun n => C.opH n h) (fun n => C.opHc n h) (hh h))
        (kap_acts s.hg0 (fun n => C.opH n h) (C.opHc 0 h))
    · exact Rel.of_acts (acts_classMapComp hem (bdd s.hH) (fun n => C.opG n γ.1) (fun n => C.opGc n γ.1) (hgg γ.1 γ.2))
        (kap_acts s.hg0 (fun n => C.opG n γ.1) (C.opGc 0 γ.1))
  refine ⟨?_, ?_⟩
  · intro x hx hB hcon
    obtain ⟨ι, hem, hr⟩ := rel D.β
    obtain ⟨hz, hk⟩ := (s.ge hem x).1 hx
    obtain ⟨x0, hx0, e0⟩ := kap_surj (C := C) (i := D.β) s.hg0 (classMapComp C f0 D.β ι x)
    refine h1 x0 ((kap_GE s.hg0 x0).2 ⟨hx0, by rw [e0]; exact hk⟩) (fun hB0 => hB (((pres_classMapComp hem (bdd s.hH)).ker x hz).1
      (e0 ▸ ((kap_pres s.hg0).ker x0 hx0).2 hB0))) (((kap_pres s.hg0).ker _ (hr.2.1 x0 hx0)).1 ?_)
    rw [← hr.2.2 x hz x0 hx0 e0.symm]
    exact ((pres_classMapComp hem (bdd s.hH)).ker _ (hr.1 x hz)).2 hcon
  · intro x hx
    obtain ⟨ι, hem, hr⟩ := rel (D.β + 1)
    obtain ⟨hz, hk⟩ := (s.ge hem x).1 hx
    obtain ⟨x0, hx0, e0⟩ := kap_surj (C := C) (i := D.β + 1) s.hg0 (classMapComp C f0 (D.β + 1) ι x)
    refine ((pres_classMapComp hem (bdd s.hH)).ker _ (hr.1 x hz)).1 ?_
    rw [hr.2.2 x hz x0 hx0 e0.symm]
    exact ((kap_pres s.hg0).ker _ (hr.2.1 x0 hx0)).2 (h2 x0 ((kap_GE s.hg0 x0).2 ⟨hx0, by rw [e0]; exact hk⟩))

end ArtinGaloisProofs.f7_72
