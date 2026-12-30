import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Symmetries.BracketWeight
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
import Gln.ArtinConjecture.AllFields.GaloisPoints.Representability
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Site
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.DerivationDualNumbers
open IsLocalRing ArtinSoluble ArtinSoluble.CA ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EisensteinContinuation₃ ArtinAllFields.EisensteinLadder TrivSqZeroExt

variable {n : ℕ} {R : Type} [CommRing R]

theorem one_mem_tri' (up : Bool) : (1 : Mat n R) ∈ tri n R up := fun i k o => by
  rw [Matrix.one_apply_ne]
  rintro rfl
  cases up <;> simp [Out] at o

theorem minor_one' (t : Fin n → R) (j) : minor t j (1 : Mat n R) = 1 := by
  rw [minor_tri t (one_mem_tri' true) j]
  simp

theorem cont_sum {T ι : Type} [TopologicalSpace T] (f : ι → T → R) (s : Finset ι) (h : ∀ i, IsCont R (f i)) :
    IsCont R fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using IsCont.const (A := R) (T := T) (0 : R)
  | insert a s ha ih => simpa [Finset.sum_insert ha] using (h a).add ih

theorem cont_prod {T ι : Type} [TopologicalSpace T] (f : ι → T → R) (s : Finset ι) (h : ∀ i, IsCont R (f i)) :
    IsCont R fun x => ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using IsCont.const (A := R) (T := T) (1 : R)
  | insert a s ha ih => simpa [Finset.prod_insert ha] using (h a).mul ih

theorem cont_a {T : Type} [TopologicalSpace T] (t : Fin n → R) (x : T → El n R) (hy : ∀ i k, IsCont R fun g => (x g).y i k)
    (he : ∀ j, IsCont R fun g => (x g).e j) (j : Fin n) : IsCont R fun g => (x g).a t j := by
  simp only [El.a, minor, Matrix.det_apply', sub_eq_add_neg, ← neg_mul]
  refine (cont_sum _ _ fun σ => (IsCont.const _).mul (cont_prod _ _ fun i => ?_)).add ((IsCont.const _).mul (he j))
  simp only [blk, Matrix.of_apply, toMat_apply]
  exact (IsCont.const _).mul (hy _ _)

def CentralElement₄ (z : Fin n → R) : El n R := ⟨1, z⟩

theorem gmul_Zc_eq (t : Fin n → R) (g : El n R) (z : Fin n → R) :
    groupLaw₂ t g (CentralElement₄ z) = ⟨g.y, fun j => g.e j + g.a t j * z j⟩ := by
  ext i k
  · simp [groupLaw₂, CentralElement₄]
  · simp only [groupLaw₂, CentralElement₄, (defect_one t i g.y).2, minor_one', El.a]
    ring

theorem gmul_Zc_comm (t : Fin n → R) (g : El n R) (z : Fin n → R) : groupLaw₂ t (CentralElement₄ z) g = groupLaw₂ t g (CentralElement₄ z) := by
  rw [gmul_Zc_eq]
  ext i k
  · simp [groupLaw₂, CentralElement₄]
  · simp only [groupLaw₂, CentralElement₄, (defect_one t i g.y).1, minor_one', El.a]
    ring

theorem uconj_gmul_Zc (t : Fin n → R) (k : Mat n R) (g : El n R) (z : Fin n → R) :
    unipotentConj t k (groupLaw₂ t g (CentralElement₄ z)) = groupLaw₂ t (unipotentConj t k g) (CentralElement₄ z) := by
  simp only [unipotentConj]
  rw [groupMul_assoc, groupMul_assoc, gmul_Zc_comm, ← groupMul_assoc, ← groupMul_assoc]

theorem uconj_Zc_of_isUni {t : Fin n → R} {k : Mat n R} {up : Bool} (hk : IsUni up k) (z : Fin n → R) : unipotentConj t k (CentralElement₄ z) = CentralElement₄ z := by
  have h := uconj_gmul_Zc t k 1 z
  rwa [one_groupMul, hk.uconj_one, one_groupMul] at h

section
variable (B : Type) [CommRing B]
def inl' : B →+* DualNumber B := TrivSqZeroExt.inlHom B B
end

theorem isLocalRing_dual [IsLocalRing R] : IsLocalRing (DualNumber R) :=
  .of_isUnit_or_isUnit_one_sub_self fun x => by
    rw [isUnit_iff_isUnit_fst, isUnit_iff_isUnit_fst (x := 1 - x), fst_sub, fst_one]
    exact IsLocalRing.isUnit_or_isUnit_one_sub_self _

theorem isCompleteNoetherianLocal_dualNumber₃ [IsCNL R] : IsCNL (DualNumber R) :=
  have := isLocalRing_dual (R := R)
  isCNL_of_finite_of_isLocalRing (inl' R) (finite_of_two _ (inr 1) fun x => ⟨x.fst, x.snd, by ext <;> simp [inl']⟩)

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {b : Frame F} {S : F.Lev}

def shiftPt (P : GPt F n R) (μ : Fin n → F.G → R) (M : F.Prime → Mat n R) : GPt F n (DualNumber R) :=
  ⟨inl' R ∘ P.t, fun g => groupLaw₂ (inl' R ∘ P.t) ((P.x g).map (inl' R)) (CentralElement₄ fun j => inr (μ j g)),
    fun v => (P.k v).map (inl' R) + (M v).map inr, fun v => inl' R ∘ P.η v⟩

theorem shiftPt_y (P : GPt F n R) (μ : Fin n → F.G → R) (M : F.Prime → Mat n R) (g) (i k) :
    ((shiftPt P μ M).x g).y i k = inl ((P.x g).y i k) := by
  simp [shiftPt, gmul_Zc_eq, inl']

theorem shiftPt_e (P : GPt F n R) (μ : Fin n → F.G → R) (M : F.Prime → Mat n R) (g) (j) :
    ((shiftPt P μ M).x g).e j = inl ((P.x g).e j) + inr ((P.x g).a P.t j * μ j g) := by
  have e := map_minor P.t (inl' R) j (P.x g).y
  simp only [shiftPt, gmul_Zc_eq, El.a, El.map, Function.comp, ← e, ← map_mul, ← map_sub]
  simp only [inl', inlHom_apply, inl_mul_inr, smul_eq_mul]

theorem snd_shiftPt (P : GPt F n R) (μ : Fin n → F.G → R) (M : F.Prime → Mat n R) :
    (shiftPt P μ M).map TrivSqZeroExt.snd = ⟨0, fun g => ⟨0, fun j => (P.x g).a P.t j * μ j g⟩, M, 0⟩ := by
  refine Univ.ext_coord fun c => ?_
  cases c with
  | t j => simp [GPt.coord, shiftPt, inl']
  | y g i k => simp [GPt.coord, shiftPt_y]
  | e g j => simp [GPt.coord, shiftPt_e]
  | k v i k => simp [GPt.coord, shiftPt, inl']
  | η v i => simp [GPt.coord, shiftPt, inl']

theorem fst_shiftPt (P : GPt F n R) (μ : Fin n → F.G → R) (M : F.Prime → Mat n R) :
    (shiftPt P μ M).map TrivSqZeroExt.fst = P := by
  refine Univ.ext_coord fun c => ?_
  cases c with
  | t j => simp [GPt.coord, shiftPt, inl']
  | y g i k => simp [GPt.coord, shiftPt_y]
  | e g j => simp [GPt.coord, shiftPt_e]
  | k v i k => simp [GPt.coord, shiftPt, inl']
  | η v i => simp [GPt.coord, shiftPt, inl']

theorem isLocPt_shift [IsCNL R] {P : GPt F n R} (h : IsLocPt b S P) (μ : Fin n → F.G → R) (M : F.Prime → Mat n R)
    (hμ : ∀ j g g', μ j (g * g') = μ j g + μ j g') (hc : ∀ j, IsCont R (μ j)) (hu : ∀ j, ∀ g ∈ inertiaOff F.G S.set, μ j g = 0)
    (ht : ∀ v, Wild v → ∀ g ∈ Tors v, ∀ j, μ j g = 0)
    (hM : ∀ v, M v ∈ tri n R (!up v) ∧ ∀ i, M v i i = 0)
    (hv : ∀ v, M v ≠ 0 → Wild v ∧ ∀ g ∈ Dec v, (P.x g).y = 1) :
    IsLocPt b S (shiftPt P μ M) := by
  have := isLocalRing_dual (R := R)
  have : IsLocalHom (inl' R) := ⟨fun a ha => by simpa [inl'] using ha.map (TrivSqZeroExt.fstHom ℕ R R)⟩
  have h' : IsLocPt b S (P.map (inl' R)) := h.map (inl' R)
  set t' : Fin n → DualNumber R := inl' R ∘ P.t with ht'
  have hxm (g) : (P.map (inl' R)).x g = (P.x g).map (inl' R) := rfl
  have hp' : IsLocalHom (TrivSqZeroExt.fstHom ℕ R R).toRingHom := ⟨fun a ha => isUnit_iff_isUnit_fst.2 ha⟩
  have hk (v) : IsUni (!up v) ((shiftPt P μ M).k v) := by
    refine ⟨fun i k o => ?_, fun i => ?_⟩
    · simp [shiftPt, (h.uni v).1 i k o, (hM v).1 i k o, inl']
    · simp [shiftPt, (h.uni v).2, (hM v).2, inl']
  have hloc (v) (hv' : Wild v) (g) (hg : g ∈ Dec v) :
      (shiftPt P μ M).loc v g = groupLaw₂ t' ((P.map (inl' R)).loc v g) (CentralElement₄ fun j => inr (μ j g)) := by
    simp only [GPt.loc, GPt.map]
    by_cases e : M v = 0
    · simp only [shiftPt, e, Matrix.map_zero (f := (inr : R → DualNumber R)) (inr_zero R), add_zero]
      exact uconj_gmul_Zc _ _ _ _
    · have hy : ((P.x g).map (inl' R)) = CentralElement₄ (inl' R ∘ (P.x g).e) := by
        refine El.ext ?_ ?_
        · simp [CentralElement₄, El.map, (hv v e).2 g hg]
        · rfl
      simp only [shiftPt, hy]
      have k1 : IsUni (!up v) ((P.k v).map (inl' R) + (M v).map inr) := hk v
      have k2 : IsUni (!up v) ((P.k v).map (inl' R)) := h'.uni v
      rw [uconj_gmul_Zc, uconj_Zc_of_isUni k1, uconj_Zc_of_isUni k2]
  have hinr : ∀ {T : Type} [TopologicalSpace T] {f : T → R}, IsCont R f → IsCont (DualNumber R) fun x => (inr (f x) : DualNumber R) := by
    intro T _ f hf
    have := (Univ.cont_map (A := R) (A' := DualNumber R) (R := R) (R' := DualNumber R) (inl' R) (IsCont.jacobson_le _) (inl' R)
      (fun _ => rfl) hf).const_smul (inr 1 : DualNumber R)
    have h3 : (fun x => (inr (f x) : DualNumber R)) = fun x => (inr 1 : DualNumber R) • inl' R (f x) := by
      funext x
      rw [smul_eq_mul]
      ext <;> simp [inl']
    rw [h3]; exact this
  refine ⟨⟨⟨?_, fun g g' => ?_, fun i k => ?_, fun j => ?_, fun g hg => ?_, hk, fun v w => ?_, fun v w g hg => ?_,
    fun v w g hg => ?_⟩, fun w d => ?_, fun w d => ?_⟩, h'.p_mem, fun c => ?_⟩
  · have h1 (j) : μ j 1 = 0 := by simpa using hμ j 1 1
    refine El.ext (Matrix.ext fun i k => ?_) (funext fun j => ?_)
    · rw [shiftPt_y, h.one]; simp [Matrix.one_apply, apply_ite (inl (M := R))]
    · simp [shiftPt_e, h.one, h1]
  · change groupLaw₂ t' _ _ = groupLaw₂ t' (groupLaw₂ t' _ _) (groupLaw₂ t' _ _)
    have e : (CentralElement₄ fun j => inr (μ j (g * g')) : El n (DualNumber R)) = groupLaw₂ t' (CentralElement₄ fun j => inr (μ j g)) (CentralElement₄ fun j => inr (μ j g')) := by
      rw [gmul_Zc_eq]
      refine El.ext rfl (funext fun j => ?_)
      simp only [CentralElement₄, El.a, minor_one', hμ, inr_add]
      rw [sub_mul, one_mul, mul_assoc, inr_mul_inr, mul_zero, sub_zero]
    rw [h.mul, map_groupMul, e]
    simp only [ht', groupMul_assoc]
    rw [← groupMul_assoc (inl' R ∘ P.t) ((P.x g').map (inl' R)) (CentralElement₄ fun j => inr (μ j g)),
      ← gmul_Zc_comm (inl' R ∘ P.t) ((P.x g').map (inl' R)) (fun j => inr (μ j g)), groupMul_assoc]
  · simpa only [shiftPt_y, inl', inlHom_apply] using Univ.cont_map (A := R) (A' := DualNumber R) (inl' R) (IsCont.jacobson_le _) (inl' R) (fun _ => rfl) (h.cont_y i k)
  · simp only [shiftPt_e]
    refine IsCont.add (Univ.cont_map (A := R) (A' := DualNumber R) (inl' R) (IsCont.jacobson_le _) (inl' R) (fun _ => rfl) (h.cont_e j)) (hinr ?_)
    have ha : IsCont R fun g => (P.x g).a P.t j := by
      exact cont_a P.t P.x h.cont_y h.cont_e j
    exact ha.mul (hc j)
  · refine El.ext (Matrix.ext fun i k => ?_) (funext fun j => ?_)
    · rw [shiftPt_y, h.unr g hg]; simp [Matrix.one_apply, apply_ite (inl (M := R))]
    · simp [shiftPt_e, h.unr g hg, hu _ g hg]
  · have e : M v = 0 := by_contra fun e => w (hv v e).1
    simp [shiftPt, e, h.k_tame v w]
  · rw [hloc v w g hg, gmul_Zc_eq]
    exact h'.tri v w g hg
  · obtain ⟨a, b⟩ := h'.tors v w g hg
    refine ⟨fun i => ?_, ?_⟩
    · have := a i
      simp only [GPt.δ, hloc v w g hg.1, gmul_Zc_eq] at this ⊢
      exact this
    · rw [hloc v w g hg.1, gmul_Zc_eq]
      funext j
      have bj := congrFun b j
      simp at bj
      simp [bj, ht v w g hg j]
  · have := h'.chart w d
    simp only [GPt.map, shiftPt, gmul_Zc_eq] at this ⊢
    exact this
  · exact h'.η_zero w d
  · have hf := h.mem c
    intro hu'
    apply hf
    have := hu'.map (TrivSqZeroExt.fstHom ℕ R R).toRingHom
    have e := congrArg (fun Q => GPt.coord Q c) (fst_shiftPt P μ M)
    simp only [GPt.coord_map] at e
    rw [map_sub, Univ.map_o] at this
    rw [← e]
    exact this

end ArtinAllFieldsProofs.DerivationDualNumbers
