import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.RestrictionOfScalars.AdelicCoordinates
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.Kron.RestrictionOfScalars
open NumberField Matrix
open ArtinSoluble.Z.K (Af Pl idem cob)
variable {A B : Type} [CommRing A] [CommRing B]

section
variable {V V' W W' X X' Y Y' : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Y']

theorem cob_map (f : V → W) (c : List W → A) (s : List V) : cob c (s.map f) = cob (fun t => c (t.map f)) s := by
  induction s generalizing c <;> simp [cob, *]
theorem cob_hom (f : A →+* B) (c : List V → A) (s : List V) : cob (fun t => f (c t)) s = f (cob c s) := by
  induction s generalizing c <;> simp [cob, *]

structure Mor (φ : A →+* B) (S : Site V X B) (T : Site W Y A) (f : V → W) (h : X ≃ₜ Y) : Prop where
  allowed : ∀ s, S.allowed s → T.allowed (s.map f)
  dom : ∀ x ∈ S.dom, h x ∈ T.dom
  supp : ∀ s x, h x ∈ T.supp (s.map f) → x ∈ S.supp s
  sym : ∀ g ∈ S.sym, ∃ k ∈ T.sym, (∀ v, f (g.1 v) = k.1 (f v)) ∧ (∀ x, h (g.2.1 x) = k.2.1 (h x)) ∧ g.2.2 = φ k.2.2

variable {φ : A →+* B} {S : Site V X B} {T : Site W Y A} {f : V → W} {h : X ≃ₜ Y}
  {S' : Site V' X' B} {T' : Site W' Y' A} {f' : V' → W'} {h' : X' ≃ₜ Y'}

theorem test_image (h : X ≃ₜ Y) {O U} (t : IsTest O U) : IsTest .univ (h '' U) :=
  ⟨t.compact.image h.continuous, h.isOpenMap _ t.isOpen, Set.subset_univ _⟩

theorem Mor.test (m : Mor φ S T f h) {U} (t : IsTest S.dom U) : IsTest T.dom (h '' U) :=
  ⟨t.compact.image h.continuous, h.isOpenMap _ t.isOpen, Set.image_subset_iff.2 fun x hx => m.dom x (t.sub hx)⟩

theorem Mor.cochain (m : Mor φ S T f h) {c} (H : T.IsCochain c) : S.IsCochain fun s U => φ (c (s.map f) (h '' U)) where
  nil := by ext; simp [H.nil]
  dist s a U U' t t' d := by
    simp only [Set.image_union, H.dist _ (m.allowed s a) _ _ (m.test t) (m.test t') (Set.disjoint_image_of_injective h.injective d), map_add]
  supp s U a t d := by
    rw [H.supp _ _ (m.allowed s a) (m.test t), map_zero]
    rw [Set.disjoint_left] at d ⊢
    rintro _ ⟨x, hx, rfl⟩ k; exact d hx (m.supp s x k)
  sym g hg s U a t := by
    obtain ⟨k, hk, h1, h2, h3⟩ := m.sym g hg
    rw [← H.sym k hk _ _ (m.allowed s a) (m.test t)]
    simp only [List.map_map, Set.image_image, Function.comp_def, h1, h2, h3, map_mul]

theorem Mor.cocycle (m : Mor φ S T f h) {n c} (H : T.IsCocycle n c) : S.IsCocycle n fun s U => φ (c (s.map f) (h '' U)) where
  toIsCochain := m.cochain H.toIsCochain
  deg s l := by ext; simp [H.deg (s.map f) (by simpa using l)]
  closed s U a t := by rw [cob_hom, ← cob_map f (c · (h '' U)), H.closed _ _ (m.allowed s a) (m.test t), map_zero]

theorem Mor.prod (m : Mor φ S T f h) (m' : Mor φ S' T' f' h') : Mor φ (S.prod S') (T.prod T') (Prod.map f f') (h.prodCongr h') where
  allowed s a := ⟨by simpa [Function.comp_def] using m.allowed _ a.1, by simpa [Function.comp_def] using m'.allowed _ a.2⟩
  dom x a := ⟨m.dom _ a.1, m'.dom _ a.2⟩
  supp s x a := ⟨m.supp _ _ (by simpa [Function.comp_def] using a.1), m'.supp _ _ (by simpa [Function.comp_def] using a.2)⟩
  sym := by
    rintro _ (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩)
    · obtain ⟨k, hk, h1, h2, h3⟩ := m.sym g hg
      exact ⟨_, .inl ⟨k, hk, rfl⟩, fun v => Prod.ext (h1 v.1) rfl, fun v => Prod.ext (h2 v.1) rfl, h3⟩
    · obtain ⟨k, hk, h1, h2, h3⟩ := m'.sym g hg
      exact ⟨_, .inr ⟨k, hk, rfl⟩, fun v => Prod.ext rfl (h1 v.2), fun v => Prod.ext rfl (h2 v.2), h3⟩

theorem cocycle_congr {n} {c c' : List V → Set X → B} (H : S.IsCocycle n c) (z : ∀ s, s.length ≠ n + 1 → c' s = (0 : Set X → B))
    (e : ∀ U, IsTest S.dom U → ∀ s : List V, c' s U = c s U) (k : ∀ g ∈ S.sym, ∀ U, IsTest S.dom U → IsTest S.dom (g.2.1 '' U)) :
    S.IsCocycle n c' where
  nil := z _ (by simp)
  dist s a U U' t t' d := by
    rw [e _ t, e _ t', e _ ⟨t.1.union t'.1, t.2.union t'.2, Set.union_subset t.3 t'.3⟩, H.dist s a U U' t t' d]
  supp s U a t d := by rw [e _ t, H.supp s U a t d]
  sym g hg s U a t := by rw [e _ t, e _ (k g hg U t), H.sym g hg s U a t]
  deg := z
  closed s U a t := by simp only [e _ t, H.closed s U a t]
end

variable {E K J J₁ J₂ : Type} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K] [Fintype J] [DecidableEq J]
  [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂] {p d : ℕ}

variable (J) in
theorem mor_map (P : Set (Pl K)) (χ : Kˣ →* A) (f : A →+* B) : Mor f (aff J P (f.toMonoidHom.comp χ)) (aff J P χ) id (.refl _) where
  allowed s a := by rw [List.map_id]; exact a
  dom _ a := a
  supp s x a := by rw [List.map_id] at a; exact a
  sym := by
    rintro _ (⟨g, rfl⟩ | ⟨g, rfl⟩)
    exacts [⟨_, .inl ⟨g, rfl⟩, fun _ => rfl, fun _ => rfl, rfl⟩, ⟨_, .inr ⟨g, rfl⟩, fun _ => rfl, fun _ => rfl, f.map_one.symm⟩]

def mapKron {P : Set (Pl K)} {χ : Kˣ →* A} (κ : Kron p d P χ) (f : A →+* B) : Kron p d P (f.toMonoidHom.comp χ) where
  c J _ _ s U := f (κ.c J s U)
  cocycle J _ _ := by simpa using (mor_map J P χ f).cocycle (κ.cocycle J)
  prod J₁ J₂ J _ _ _ _ _ _ e := by
    obtain ⟨u, h, c, H⟩ := κ.prod J₁ J₂ J e
    refine ⟨u, _, ((mor_map J₁ P χ f).prod (mor_map J₂ P χ f)).cochain c, fun s U U' a t t' => ?_⟩
    simp [H s U U' a t t', cob_hom]
  monic J _ _ := by
    obtain ⟨t, U, h1, h2, h3⟩ := κ.monic J
    exact ⟨t, U, h1, h2, by simpa only [kuhn, map_natCast, map_sub, map_one, map_sum, map_zsmul] using map_dvd f h3⟩

theorem aff_test (P : Set (Pl K)) (χ : Kˣ →* A) : ∀ g ∈ (aff J P χ).sym, ∀ U, IsTest .univ U → IsTest .univ (g.2.1 '' U) := by
  rintro _ (⟨g, rfl⟩ | ⟨g, rfl⟩) U t
  · have : ∀ (g : GL J K) y, act P g⁻¹ (act P g y) = y := fun g => eq_of_pt P fun t => by simp [act_pt, actRat, -coe_units_inv]
    exact test_image ⟨⟨act P g, act P g⁻¹, this g, this g⁻¹⟩, continuous_act P _, continuous_act P _⟩ t
  · exact test_image (Homeomorph.addLeft (pt P g)) t

variable (b : Module.Basis (Fin d) E K) (P : Set (Pl E)) (χ : Eˣ →* A)

theorem along_res {F : Submodule K (J → K)} {t} (h : t ∈ along F) : resRat b t ∈ along (resSub b F) := by
  rw [resRat_eq]
  exact ⟨(co b).surjective.forall.2 fun l hl => by rw [co_dot, h.1 l ((mem_resSub b).1 hl), map_zero], (mem_resSub b).2 h.2⟩

variable (J) in
theorem mor_res : Mor (.id A) (aff J (above K P) (χ.comp (Units.map (Algebra.norm E (S := K))))) (aff (J × Fin d) P χ) (restrictScalarsVertex b)
    (hom b P).toHomeomorph where
  allowed s a := List.forall_mem_map.2 fun u hu => List.forall_mem_map.2 fun v hv => by
    simpa only [restrictScalarsVertex_eq, resRat_coe, map_sub] using along_res b (a u hu v hv)
  dom _ _ := trivial
  supp s x a v hv := by
    apply stable_of_hom b P
    have := a _ (List.mem_map_of_mem hv)
    simp only [List.map_map, Function.comp_def, restrictScalarsVertex_eq, map_sub, hom_pt] at this ⊢
    exact this
  sym := by
    rintro _ (⟨g, rfl⟩ | ⟨g, rfl⟩)
    · refine ⟨_, .inl ⟨restrictScalarsGL₂ b g, rfl⟩, fun v => ?_, hom_act b P g, congrArg χ (det_restrictScalarsGL b g).symm⟩
      simp only [restrictScalarsVertex_eq]
      refine Prod.ext (Prod.ext (map_mul (restrictScalarsGL₂ b) g v.1.1) (SetLike.coe_injective ?_)) (resRat_act b g v.2)
      show co b '' ((g.val *ᵥ ·) '' v.1.2) = ((restrictScalarsGL₂ b g).val *ᵥ ·) '' (co b '' v.1.2)
      simp only [Set.image_image, restrictScalarsGL_mulVec_coord]
    · refine ⟨_, .inr ⟨resRat b g, rfl⟩, fun v => Prod.ext rfl ?_, fun x => ?_, rfl⟩
      · show resRat b (g + v.2) = resRat b g + resRat b v.2
        simp only [resRat_coe, map_add]
      · show hom b P (_ + x) = _ + hom b P x
        rw [map_add, hom_pt]

variable (e : J₁ ⊕ J₂ ≃ J)

variable (d) in
def resEq : (J₁ × Fin d) ⊕ (J₂ × Fin d) ≃ J × Fin d := (Equiv.sumProdDistrib _ _ _).symm.trans (e.prodCongr (.refl _))

theorem res_sumVec {R S : Type} (f : R → Fin d → S) (y : (J₁ → R) × (J₂ → R)) :
    (fun a : J × Fin d => f (sumVec e y a.1) a.2) = sumVec (resEq d e) (fun a => f (y.1 a.1) a.2, fun a => f (y.2 a.1) a.2) := by
  ext ⟨j, i⟩; obtain ⟨j | j, rfl⟩ := e.surjective j <;> simp [sumVec, resEq]

theorem hom_sumVec (y) : hom b P (sumVec e y) = sumVec (resEq d e) (hom b P y.1, hom b P y.2) :=
  res_sumVec e (fun y i => idem P * adelicExtension (b.traceDual.coord i) y + idem Pᶜ * adelicExtension (b.coord i) y) y

theorem co_sumVec (y) : co b (sumVec e y) = sumVec (resEq d e) (co b y.1, co b y.2) := res_sumVec e (fun y i => b.repr y i) y

theorem res_sumVertex (v) : restrictScalarsVertex b (sumVertex e v) = sumVertex (resEq d e) (restrictScalarsVertex b v.1, restrictScalarsVertex b v.2) := by
  simp only [restrictScalarsVertex_eq, sumVertex, sumLinearVertex, resRat_eq, co_sumVec, Prod.mk.injEq, and_true]
  constructor
  · ext ⟨j, i⟩ ⟨k, l⟩
    rw [restrictScalarsGL_apply]
    obtain ⟨j | j, rfl⟩ := e.surjective j <;> obtain ⟨k | k, rfl⟩ := e.surjective k <;> simp [directSumGL, resEq, restrictScalarsGL_apply]
  · ext l
    obtain ⟨l, rfl⟩ := (co b).surjective l
    rw [mem_resSub]
    exact (and_congr (mem_resSub b (F := v.1.1.2) (l := l ∘ e ∘ .inl)) (mem_resSub b (F := v.2.1.2) (l := l ∘ e ∘ .inr))).symm

def sumHomeo (R : Type) [TopologicalSpace R] : (J₁ → R) × (J₂ → R) ≃ₜ (J → R) where
  toFun := sumVec e
  invFun y := (fun j => y (e (.inl j)), fun j => y (e (.inr j)))
  left_inv y := by simp [sumVec]
  right_inv y := by funext j; obtain ⟨j | j, rfl⟩ := e.surjective j <;> simp [sumVec]
  continuous_toFun := continuous_pi fun j => by obtain ⟨j | j, rfl⟩ := e.surjective j <;> simp [sumVec] <;> fun_prop
  continuous_invFun := by fun_prop

def resKron (κ : Kron p 1 P χ) : Kron p d (above K P) (χ.comp (Units.map (Algebra.norm E (S := K)))) where
  c J _ _ s U := κ.c (J × Fin d) (s.map (restrictScalarsVertex b)) (resSet b P U)
  cocycle J _ _ := by
    have H := κ.cocycle (J × Fin d)
    rw [mul_one, Fintype.card_prod, Fintype.card_fin] at H
    refine cocycle_congr ((mor_res J b P χ).cocycle H) (fun s l => ?_) (fun U t s => ?_) (aff_test _ _)
    · rw [H.deg _ (by simpa using l)]; rfl
    · rw [resSet_eq b P t]; rfl
  prod J₁ J₂ J _ _ _ _ _ _ e := by
    obtain ⟨u, h, c, H⟩ := κ.prod _ _ _ (resEq d e)
    have m := (mor_res J₁ b P χ).prod (mor_res J₂ b P χ)
    refine ⟨u, fun s U => h (s.map (Prod.map (restrictScalarsVertex b) (restrictScalarsVertex b))) (Prod.map (hom b P) (hom b P) '' U), m.cochain c, fun s U U' a t t' => ?_⟩
    have h1 := H _ (hom b P '' U) (hom b P '' U') (m.allowed s a) ((mor_res J₁ b P χ).test t) ((mor_res J₂ b P χ).test t')
    have tt : IsTest .univ (sumVec e '' U ×ˢ U') := test_image (sumHomeo e (Af K)) ⟨t.1.prod t'.1, t.2.prod t'.2, subset_rfl⟩
    have h2 : resSet b P (sumVec e '' U ×ˢ U') = sumVec (resEq d e) '' (hom b P '' U) ×ˢ (hom b P '' U') := by
      rw [resSet_eq b P tt, Set.prod_image_image_eq]; simp only [Set.image_image, hom_sumVec]
    rw [cob_map] at h1
    simpa only [h2, resSet_eq b P t, resSet_eq b P t', Set.prodMap_image_prod, mul_one, Fintype.card_prod, Fintype.card_fin, ← List.map_take,
      ← List.map_drop, List.map_map, Prod.map_fst', Prod.map_snd',
      show restrictScalarsVertex b ∘ sumVertex e = sumVertex (resEq d e) ∘ Prod.map (restrictScalarsVertex b) (restrictScalarsVertex b) from funext (res_sumVertex b e)] using h1
  monic J _ _ := by
    obtain ⟨t, U, h1, h2, h3⟩ := κ.monic (J × Fin d)
    obtain ⟨t, rfl⟩ := (resRat_surj b).comp_left t
    obtain ⟨U, hU, rfl⟩ : ∃ V, IsTest .univ V ∧ hom b P '' V = U :=
      ⟨_, test_image (hom b P).toHomeomorph.symm h1, (hom b P).toEquiv.image_symm_image U⟩
    rw [show Fintype.card J * d = Fintype.card (J × Fin d) * 1 by simp]
    refine ⟨t, U, hU, fun i => ⟨⟨by simp, ?_⟩, (hom b P).injective.image_injective ?_⟩, ?_⟩
    · simpa [resRat_eq] using (h2 i).1.2
    · simpa only [Set.image_image, map_add, hom_pt, Function.comp] using (h2 i).2
    · have : resSub (J := J) b ⊥ = ⊥ := by simp [resSub]
      simpa only [kuhn, List.map_ofFn, Function.comp_def, restrictScalarsVertex_eq, this, map_one, resRat_coe, map_sum, resSet_eq b P hU] using h3

end ArtinAllFields.Kron.RestrictionOfScalars
