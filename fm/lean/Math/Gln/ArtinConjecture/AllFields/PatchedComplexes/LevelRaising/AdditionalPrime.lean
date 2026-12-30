import Gln.ArtinConjecture.AllFields.PatchedComplexes.LevelRaising.GoodWords
import Gln.ArtinConjecture.AllFields.PatchedComplexes.LevelRaising.QuasiIsomorphism
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.Word
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.LevelRaising
open CategoryTheory ArtinSoluble Iwasawa IsLocalRing Fld.Lev
open OperatorCalculus.RankOneValues (rho hmap V)

section
variable {A R ι : Type} [CommRing A] [CommRing R] {x : A →+* R} {C : OperatorCalculus.Coeff x} {Y Y' : Cx A} {j : ℤ} {z : End Y}

theorem homologyMap_smul₄ (a : A) (f : Y ⟶ Y) : hmap C j (a • f) = x a • hmap C j f := OperatorCalculus.RankOneValues.rho_smul C j a f

theorem homologyMap_sub₂ (f g : Y ⟶ Y) : hmap C j (f - g) = hmap C j f - hmap C j g := eq_sub_of_add_eq (by rw [← OperatorCalculus.RankOneValues.cohomologyMap_add₂, sub_add_cancel])

theorem inter_list {κ : Type} (f : OperatorCalculus.RankOneValues.H C j Y →ₗ[R] OperatorCalculus.RankOneValues.H C j Y') (a : κ → (Y ⟶ Y)) (b : κ → (Y' ⟶ Y')) (L : List κ)
    (h : ∀ k ∈ L, ∀ v, f (hmap C j (a k) v) = hmap C j (b k) (f v)) (v) :
    f (rho C j (L.map fun k => End.of (a k)).prod v) = rho C j (L.map fun k => End.of (b k)).prod (f v) := by
  rw [← List.attach_map_val, ← L.attach_map_val (f := fun k => End.of (b k))]
  exact inter_prod (κ := {k // k ∈ L}) f (fun k => End.of (a k)) (fun k => End.of (b k)) (fun k => h k k.2) L.attach v

theorem homologyMap_sum (s : Finset ℕ) (f : ℕ → (Y ⟶ Y)) : hmap C j (∑ i ∈ s, f i) = ∑ i ∈ s, hmap C j (f i) := map_sum (rho C j) f s

theorem rho_tt (K : OperatorComplex A ι) (a) : rho C j (tt K a) = hmap C j (K.op a.1) - x a.2 • 1 :=
  (homologyMap_sub₂ _ _).trans (by rw [homologyMap_smul₄, OperatorCalculus.RankOneValues.cohomologyMap_id₃])

theorem Cong.val {t : ι → End Y} {l : List ι} {f g : End Y} (c : Cong C t l j f g) (h : Good C j z) (cz : z ∈ cen C t l j)
    (t0 : ∀ a ∈ l, V (rho C j z) (rho C j (t a)) (0 : R)) {r s : R} (hf : V (rho C j z) (rho C j f) r) (hg : V (rho C j z) (rho C j g) s) :
    r = s := by
  have k {m} (hm : m ∈ tid C t l j) : V (rho C j z) m (0 : R) := by
    induction hm using AddSubmonoid.closure_induction with
    | mem _ k =>
      obtain ⟨a, ha, g, -, rfl⟩ := k
      obtain ⟨m, e⟩ := t0 a ha
      rw [((mem_cen.1 cz a ha).pow_right m).right_comm, ← pow_add] at e
      exact ⟨m + m, by simp [← mul_assoc, e]⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ a b => simpa using a.add b
  exact sub_eq_zero.1 (h.line.choose_spec.val_zero (hf.sub (by simpa using hg.add (k c.2.2))))

theorem good_of_cuts (h : OperatorCalculus.Cuts x z j) (e : OperatorCalculus.ideal x z j = ⊥) : Good (OperatorCalculus.tens x) j z := by
  refine ⟨fun i hi => (h.above i hi).imp fun n k => by rw [← map_pow]; exact OperatorCalculus.RankOneValues.cohomologyMap_eq_zero_of_rankAt _ k, ?_⟩
  obtain ⟨m, s⟩ := h.riesz j
  obtain ⟨c, hc⟩ := h.exists_val z
  have := isLocalHom_of_le_jacobson_bot _ (e.le.trans bot_le)
  have uc : IsUnit c := .of_map _ _ (h.isUnit hc)
  have fr (r : R) (k : OperatorCalculus.Val x z j 0 r) : r = 0 := e.le (OperatorCalculus.mem_ideal.2 k)
  simp only [OperatorCalculus.RankOneValues.val_iff, map_zero] at hc fr
  generalize OperatorCalculus.tens x = C at *
  obtain ⟨n, t, k⟩ : ∃ (n : ℕ) (t : OperatorCalculus.RankOneValues.H C j Y), ∀ v, ∃ r : R, (rho C j z ^ n) v = r • t := by
    obtain ⟨a, n, w, t, φ, I, u, -, hw, -, K⟩ := OperatorCalculus.RankOneValues.exists_cycle h
    obtain ⟨cy, k, -⟩ := K C fun _ h => h
    refine ⟨n, OperatorCalculus.RankOneValues.cls C j ⟨_, cy⟩, u.smul_bijective.2.forall.2 ((OperatorCalculus.RankOneValues.cls_surj C j).forall.2 fun v => ⟨OperatorCalculus.CoefficientChange.form C φ v, ?_⟩)⟩
    rw [map_smul, ← LinearMap.smul_apply, ← map_pow, ← OperatorCalculus.RankOneValues.rho_smul, ← hw, OperatorCalculus.RankOneValues.rho_cls, ← map_smul, ← sub_eq_zero, ← map_sub, OperatorCalculus.RankOneValues.cls_zero]
    exact k v.1 v.2
  replace k (v) : ∃ r : R, (rho C j z ^ (m + n)) v = r • (rho C j z ^ m) t := (k v).imp fun r e => by simp [pow_add, e]
  refine ⟨(rho C j z ^ m) t, ⟨c, uc, LinearMap.congr_fun (hc.eigen (OperatorCalculus.RankOneValues.rho_split_of_splitAt C s) rfl) t⟩, fun r e => fr r ⟨m + n, ?_⟩, _, k⟩
  ext v
  obtain ⟨s, k⟩ := k ((rho C j z ^ (m + n)) v)
  simp [k, smul_comm r s, e]

theorem euler_relation_mem_tid (K : OperatorComplex A ι) (b : ℕ → ι) (e : ℕ → A) (N : ℕ) (g : ℕ → (K.X ⟶ K.X)) {f f' : K.X ⟶ K.X} (b0 : K.op (b 0) = 𝟙 _) (e0 : e 0 = 1)
    (h : Null ⊥ 0 (mat (f - ∑ i ∈ Finset.range (N + 1), g i ≫ K.op (b i)))) (h' : f' = ∑ i ∈ Finset.range (N + 1), e i • g i)
    (c : ∀ i, End.of (g i) ∈ cen C (tt K) ((List.range N).map fun i => (b (i + 1), e (i + 1))) j) :
    hmap C j f - hmap C j f' ∈ tid C (tt K) ((List.range N).map fun i => (b (i + 1), e (i + 1))) j := by
  replace h := homologyMap_eq_zero_of_null C h j
  rw [homologyMap_sub₂, sub_eq_zero] at h
  rw [h, h', homologyMap_sum, homologyMap_sum, ← Finset.sum_sub_distrib, Finset.sum_range_succ']
  refine add_mem (sum_mem fun i hi => AddSubmonoid.subset_closure ⟨_, List.mem_map_of_mem (a := i) hi, _, c (i + 1), ?_⟩) (by simp [b0, e0])
  rw [rho_tt, homologyMap_smul₄, OperatorCalculus.RankOneValues.cohomologyMap_comp₆]; rfl

theorem homologyMap_eq_of_homotopy {f g : Y ⟶ Y'} (h : OperatorCalculus.Htpy f g) : hmap C j f = hmap C j g := OperatorCalculus.RankOneValues.cohomologyMap_congr_of_rankAt C (h.null x j)

theorem homologyMap_comm_of_homotopy {f : Y ⟶ Y'} {a : Y ⟶ Y} {b} (h : OperatorCalculus.Htpy (a ≫ f) (f ≫ b)) (v) : hmap C j f (hmap C j a v) = hmap C j b (hmap C j f v) := by
  simpa [OperatorCalculus.RankOneValues.cohomologyMap_comp₆] using LinearMap.congr_fun (homologyMap_eq_of_homotopy h) v

theorem homologyMap_comp_bijective {f : Y ⟶ Y'} {g : Y' ⟶ Y} {c : A} (u : IsUnit (x c)) (h : OperatorCalculus.Htpy (f ≫ g) (c • 𝟙 _)) :
    Function.Bijective (hmap C j g ∘ hmap C j f) := by
  rw [← LinearMap.coe_comp, ← OperatorCalculus.RankOneValues.cohomologyMap_comp₆, homologyMap_eq_of_homotopy h, homologyMap_smul₄, OperatorCalculus.RankOneValues.cohomologyMap_id₃]
  exact u.smul_bijective

theorem exists_div {p N : ℕ} {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CA.IsCNL A] [PComplete p A] {φ : G}
    (inf : ¬ IsOfFinOrder φ) (X : Fin N → A) {l : G → A} (h : IsLetter l) : ∃ k, IsLetter k ∧
    l = ∑ i ∈ Finset.range (N + 1), (∏ j, (1 - Polynomial.C (X j) * Polynomial.X)).coeff i • fun g => (k (g * φ ^ i) : A) := by
  set P := ∏ j, (1 - Polynomial.C (X j) * Polynomial.X)
  have P0 : P.coeff 0 = 1 := by simp [P, Polynomial.coeff_zero_prod]
  have d : P.natDegree ≤ N := (Polynomial.natDegree_prod_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ 1 fun _ _ => by compute_degree).trans (by simp))
  obtain ⟨k, hk, rfl⟩ := h.exists_conv (Polynomial.aeval (of A φ) P)
    ((isPrimitive_aeval inf (P := P) fun e => by simpa [P0] using congr(($e).coeff 0)).mapCoeff_mem_nonZeroDivisors (residue A) ⊥
      fun a ha => Ideal.le_radical ((residue_eq_zero_iff a).2 ha))
  refine ⟨k, hk, funext fun g => ?_⟩
  have l := LetterLinearForms.left hk g
  change l.integ_linear.mk' _ (Polynomial.aeval (of A φ) P) = _
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le d), map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, ← map_pow, IsLinearMap.mk'_apply, l.integ_of]; rfl

theorem letter_sum {G M : Type} [CommGroup G] [TopologicalSpace G] [CA.IsCNL A] [AddCommGroup M] [Module A M] {Z : (G → A) → M}
    (h : ∀ (c : A) l l', IsLetter l → IsLetter l' → Z (c • l + l') = c • Z l + Z l') (s : Finset ℕ) (e : ℕ → A) {k : ℕ → G → A}
    (hk : ∀ i, IsLetter (k i)) : Z (∑ i ∈ s, e i • k i) = ∑ i ∈ s, e i • Z (k i) := by
  induction s using Finset.induction with
  | empty => simpa using h 1 0 0 (isLetter_const 0) (isLetter_const 0)
  | insert a s m ih => rw [Finset.sum_insert m, Finset.sum_insert m, h _ _ _ (hk a) (LetterLinearForms.sum _ fun i => (hk i).smul _), ih]

end

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {O Γ R : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] {Pa : Patched E O}

structure Raised (C : Chains S N (Iwasawa O Γ)) (x : Pt O Γ R) (j : ℤ) (vZ : ∀ T : F.Lev, (T.LevelClassGroup → Iwasawa O Γ) → R) (vH : Place p → ℕ → R)
    (𝒮 : Set (S.Fam N)) (z : List (S.LevelClassGroup → Iwasawa O Γ)) : Prop where
  supp : S.IsSupport 𝒮
  letter : ∀ l ∈ z, IsLetter l
  unit : ∀ l ∈ z, IsUnit (vZ S l)
  good : Good (OperatorCalculus.tens x) j (C.word 𝒮 z)
  zeta : ∀ T ≥ S, ∀ l, IsLetter l → V (rho (OperatorCalculus.tens x) j (C.word 𝒮 z)) (hmap _ j (C.Z 𝒮 T l)) (vZ T l)
  hecke : ∀ w ∉ S, ∀ i, V (rho (OperatorCalculus.tens x) j (C.word 𝒮 z)) (hmap _ j (C.hecke 𝒮 (F.prime w) i)) (vH w i)

variable {x : Pt O Γ R} {j : ℤ} {vZ : ∀ T : F.Lev, (T.LevelClassGroup → Iwasawa O Γ) → R} {vH : Place p → ℕ → R} {z : List (S.LevelClassGroup → Iwasawa O Γ)}

theorem word_map {κ : Type} (C : Chains S N (Iwasawa O Γ)) (𝒮) (f : κ → T.LevelClassGroup → Iwasawa O Γ) (L : List κ) :
    C.word 𝒮 (L.map f) = (L.map fun k => End.of (C.Z 𝒮 T (f k))).prod := congrArg List.prod List.map_map

theorem Raised.add {w : Place p} (hw : w ∉ S) {φ : F.G} (fr : w.IsFrob F.G φ) {δ : (S.add w).Tor N →ₜ* Γ} {𝒮}
    (h : Raised (Pa.ch (δ.comp (S.toTor _ N le_rfl))) x j vZ vH 𝒮 z) (B : Pa.Basic (δ.comp (S.toTor _ N le_rfl)) 𝒮) (lev : Pa.Level hw φ δ 𝒮)
    (inf : ¬ IsOfFinOrder (S.toCl φ)) (nil : IsNilpotent (p : R)) (X : 𝔾 p → Fin N → Iwasawa O Γ)
    (hX : ∀ g i, of O (δ ((S.add w).emb i ((S.add w).loc w g))) = X g i) (unr : ∀ g ∈ w.I, ∀ i, x (X g i) = 1)
    (dis : ∀ i k, i ≠ k → IsUnit (x (X φ i - X φ k))) (roots : ∀ i, vH w i = x ((∏ j, (1 - Polynomial.C (X φ j) * Polynomial.X)).coeff i)) :
    ∃ z', Raised (Pa.ch δ) x j vZ vH (raise _ 𝒮) z' := by
  have _ : CA.IsCNL (Iwasawa O Γ) := {}
  obtain ⟨K, α, β, m, kos, cα, int, cβ, n1, n2⟩ := lev
  simp only [hX] at kos cα int cβ n1 n2
  have hd : Ideal.span {x | ∃ g ∈ w.I, ∃ i, x = X g i - 1} ≤ RingHom.ker x := Ideal.span_le.2 (by
    rintro _ ⟨g, hg, i, rfl⟩; simp [unr g hg])
  choose f bij sq using exists_bijective_intertwining_hmap (OperatorCalculus.tens x) hd (fun a ha => by
    obtain ⟨a, b, hb, rfl⟩ := Ideal.mem_span_singleton_sup.1 ha
    simp [RingHom.mem_ker.1 (hd hb)]) nil
    (by rw [map_pow, map_prod]; exact (IsUnit.prod_iff.2 fun a ha => dis _ _ (Finset.mem_offDiag.1 ha).2.2).pow _) cα cβ n1 n2
  obtain ⟨z, rfl⟩ : ∃ L : List {l : S.LevelClassGroup → Iwasawa O Γ // IsLetter l}, L.map (·.1) = z := CanLift.prf z h.letter
  choose k hk ek using fun l : {l : S.LevelClassGroup → Iwasawa O Γ // IsLetter l} => exists_div inf (X φ) l.2
  have P0 : (∏ j, (1 - Polynomial.C (X φ j) * Polynomial.X)).coeff 0 = 1 := by simp [Polynomial.coeff_zero_prod]
  generalize ∏ j, (1 - Polynomial.C (X φ j) * Polynomial.X) = P at *
  let C := Pa.ch (δ.comp (S.toTor _ N le_rfl))
  let K₀ : OperatorComplex (Iwasawa O Γ) (Name S (S.add w) (Iwasawa O Γ)) := ⟨C.Y 𝒮, C.op 𝒮⟩
  let ts := (List.range N).map fun i => ((.hecke w hw (i + 1) : Name S (S.add w) (Iwasawa O Γ)), P.coeff (i + 1))
  let nm (l) : Name S (S.add w) (Iwasawa O Γ) := .zeta _ le_rfl (k l ∘ lower (S.le_add w)) ((hk l).comp _)
  have cn (i) {T} (le : S ≤ T) {l} (hl : IsLetter l) : End.of (C.Z 𝒮 T l) ∈ cen (OperatorCalculus.tens x) (tt K₀) ts i :=
    mem_cen.2 (List.forall_mem_map.2 fun a _ => by
      rw [rho_tt]
      exact (commute_of_inter _ (B.comm w hw (a + 1) (.zeta T le l hl)) i).sub_left ((Commute.one_left _).smul_left _))
  have cg (i l) : Cong (OperatorCalculus.tens x) (tt K₀) ts i (End.of (K₀.op (nm l))) (End.of (C.Z 𝒮 S l.1)) :=
    ⟨cn i (S.le_add w) ((hk l).comp _), cn i le_rfl l.2, euler_relation_mem_tid K₀ (.hecke w hw) P.coeff N (fun i => C.Z 𝒮 S fun g => k l (g * S.toCl φ ^ i))
      (B.degree w hw).1 P0 (B.euler S le_rfl w hw φ fr _ (hk l))
      ((congrArg _ (ek l)).trans (letter_sum (B.linear S le_rfl) _ _ fun _ => (hk l).translate _)) fun _ => cn i le_rfl ((hk l).translate _)⟩
  have cw (i) : Cong (OperatorCalculus.tens x) (tt K₀) ts i (wd K₀ (z.map nm)) (C.word 𝒮 (z.map (·.1))) := by
    rw [word_map, wd, List.map_map]; exact Cong.prod (cg i) z
  have t0 : ∀ a ∈ ts, V (rho (OperatorCalculus.tens x) j (C.word 𝒮 (z.map (·.1)))) (rho (Y := K₀.X) (OperatorCalculus.tens x) j (tt K₀ a)) (0 : R) :=
    List.forall_mem_map.2 fun a _ => by
      have := (h.hecke w hw (a + 1)).add (OperatorCalculus.RankOneValues.V.one.smul (-vH w (a + 1)))
      rw [mul_one, add_neg_cancel, neg_smul, ← sub_eq_add_neg, roots] at this
      rw [rho_tt]; exact this
  obtain ⟨g₁, v₁⟩ := Good.koszul (K := K₀) h.good kos B.nonpos _ cw t0
  obtain ⟨g₂, v₂⟩ := g₁.equiv (z' := (Pa.ch δ).word (raise _ 𝒮) (z.map fun l => k l ∘ lower (S.le_add w))) f bij fun i => by
    rw [word_map, wd, List.map_map]
    exact inter_list (f i) (fun l => K.op (nm l)) (fun l => (Pa.ch δ).op _ (nm l)) z fun l _ => sq i (int (nm l) fun _ _ _ e => by cases e)
  refine ⟨_, isSupport_raise (S.le_add w) h.supp, ?_, ?_, g₂, fun T le l hl => ?_, fun v hv i => ?_⟩
  · exact List.forall_mem_map.2 fun l _ => (hk l).comp _
  · refine List.forall_mem_map.2 fun l hl => ?_
    rw [(cg j l).val h.good (cw j).2.1 t0 (h.zeta _ (S.le_add w) _ ((hk l).comp _)) (h.zeta S le_rfl _ l.2)]
    exact h.unit _ (List.mem_map_of_mem hl)
  · exact v₂ _ _ _ (v₁ (.zeta T le l hl) _ (h.zeta T ((S.le_add w).trans le) l hl)) (sq j (int (.zeta T le l hl) fun _ _ _ e => by cases e))
  · have hv' : v ∉ S := fun m => hv (S.le_add w m)
    exact v₂ _ _ _ (v₁ (.hecke v hv' i) _ (h.hecke v hv' i)) (sq j (int (.hecke v hv' i) fun _ _ _ e => by cases e; exact hv))

theorem Raised.support [IsLocalRing R] (H : Pa.Imports) (hS : S.Ample) {δ : S.Tor (n + 1) →ₜ* Γ} {𝒮 𝒮'} (h : Raised (Pa.ch δ) x j vZ vH 𝒮 z)
    (reg : S.IsRegularPt (x.pull δ).centre) (s : S.IsSupport 𝒮') (e : ∀ J, (fun _ => J) ∈ 𝒮 ↔ (fun _ => J) ∈ 𝒮') :
    Raised (Pa.ch δ) x j vZ vH 𝒮' z := by
  classical
  have : ¬ Finset.inf {I | S.IsFamily I ∧ ¬ (I ∈ 𝒮 ↔ I ∈ 𝒮')} (S.famIdeal O) ≤ (x.pull δ).centre := fun le => by
    obtain ⟨I, m, le⟩ := (Ideal.IsPrime.inf_le' inferInstance).1 le
    replace m := (Finset.mem_filter.1 m).2
    obtain ⟨J, rfl⟩ : ∃ J, I = fun _ => J := (isEmpty_or_nonempty S.primes).elim (fun _ => ⟨∅, Subsingleton.elim _ _⟩)
      fun ⟨v⟩ => ⟨I v, funext fun u => reg I m.1 le u v⟩
    exact m.2 (e J)
  obtain ⟨b, hb, u⟩ := SetLike.not_le_iff_exists.1 this
  obtain ⟨k, f, g, h1, h2, sq⟩ := H.equiv_off (δ := δ) hS h.supp s (b := b) fun I a c =>
    Submodule.mem_finsetInf.1 hb I (Finset.mem_filter.2 ⟨Finset.mem_univ _, a, c⟩)
  replace u : IsUnit (x (push O δ b ^ k)) := by rw [map_pow]; exact IsUnit.pow _ (not_not.1 u)
  have sZ (i T) (le : S ≤ T) (l) (hl : IsLetter l) :=
    homologyMap_comm_of_homotopy (C := OperatorCalculus.tens x) (j := i) (f := f) (a := (Pa.ch δ).Z 𝒮 T l) (b := (Pa.ch δ).Z 𝒮' T l) (sq (.zeta T le l hl)).1
  have bij (i) : Function.Bijective (hmap (OperatorCalculus.tens x) i f) :=
    ⟨(homologyMap_comp_bijective (C := OperatorCalculus.tens x) (j := i) u h1).1.of_comp, (homologyMap_comp_bijective (C := OperatorCalculus.tens x) (j := i) u h2).2.of_comp⟩
  obtain ⟨g₂, v₂⟩ := h.good.equiv (z' := (Pa.ch δ).word 𝒮' z) (fun i => hmap _ i f) bij fun i =>
    inter_list (hmap _ i f) ((Pa.ch δ).Z 𝒮 S) ((Pa.ch δ).Z 𝒮' S) z fun l m => sZ i S le_rfl l (h.letter l m)
  exact ⟨s, h.letter, h.unit, g₂, fun T le l hl => v₂ _ _ _ (h.zeta T le l hl) (sZ j T le l hl),
    fun w hw i => v₂ _ _ _ (h.hecke w hw i) (homologyMap_comm_of_homotopy (sq (.hecke w hw i)).1)⟩

end ArtinAllFields.CyclicPatchedModules.LevelRaising
