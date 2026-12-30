import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.Existence
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Slope.Koszul
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Slope.CompactMaps
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical TensorProduct
namespace ArtinAllFields.EF.An.SmallSlope
open CategoryTheory CochainComplex _root_.ArtinAllFields.Cx Sh KosBC RankInduction₂.InductionComplexes Places

section
variable {R G H ι : Type} [CommRing R] [Group G] [Group H] [TopologicalSpace H] {Φ : Rep.{0} R H ⥤ Rep.{0} R G} [Φ.Additive] {X Y : Kos ι (Rep.{0} R G)}
  {n r r' : ℕ} {c : ι → R} {l : List ι} {A : Rep.{0} R G}

variable (Φ n r c l X) in
def WordFactorsDegreewise : Prop := ∀ k, Fac Φ n r (word c (fun a => (X.U a).f k) l)

theorem WordFactorsDegreewise.cone (h : WordFactorsDegreewise Φ X n r c l) (h' : WordFactorsDegreewise Φ Y n r' c l) (f : X ⟶ Y) : WordFactorsDegreewise Φ (coneOf f) n (r + r') c l := fun k => by
  have := ((h _).comp ((mappingCone.fst f.1).1.v k _ rfl) ((mappingCone.inl f.1).v _ k (by omega))).add
    ((h' k).comp ((mappingCone.snd f.1).v k k (add_zero k)) ((mappingCone.inr f.1).f k))
  rwa [← reassoc_of% word_comp c (fun a => PatchedBaseChange.map_fst (f.2 a).symm k _ rfl) l, ← reassoc_of% word_comp c (fun a => PatchedBaseChange.map_snd (f.2 a).symm k) l,
    ← Preadditive.comp_add, mappingCone.id_X, Category.comp_id] at this

theorem WordFactorsDegreewise.cones (h : WordFactorsDegreewise Φ X n r c l) (s : List ι) : WordFactorsDegreewise Φ ((Kos.cones s).obj X) n (r * 2 ^ s.length) c l := by
  induction s with
  | nil => rw [List.length_nil, pow_zero, mul_one]; exact h
  | cons a s ih => rw [List.length_cons, pow_succ, ← mul_assoc, mul_two]; exact ih.cone ih (PatchedBaseChange.opU _ a)

theorem Fac.one {U : ι → (A ⟶ A)} (h : Fac Φ n r (word c U l)) {s} (e : ∀ a, (Kos.of (Sh.one.obj A) s).U a = Sh.one.map (U a)) : WordFactorsDegreewise Φ (.of (Sh.one.obj A) s) n r c l := fun k => by
  rw [funext e]
  change Fac Φ n r (word c (fun a => (Sh.one.map (U a)).f k) l)
  obtain rfl | ne := eq_or_ne k 0
  · rw [funext fun a => one_map (U a)]; exact h
  · rw [(HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 A k ne).eq_of_src (word ..) (0 ≫ word c U l ≫ 0)]; exact h.comp 0 0

theorem IsInducedFromSmooth.cones {P} (h : IsInducedFromSmooth Φ n P A) (s) (l : List ι) : letI Z := ((Kos.cones l).obj (.of (Sh.one.obj A) s)).C; Within l.length Z ∧ ∀ k, IsInducedFromSmooth Φ n P (Z.X k) := by
  induction l with
  | nil =>
    have z := HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 A
    exact ⟨fun k _ => z k (by omega), fun k => by obtain rfl | ne := eq_or_ne k 0; exacts [h, .zero (z k ne)]⟩
  | cons a l ih => exact ⟨fun k (_ : l.length + 1 < _) => (mappingCone.isZero_X_iff _ _).2 ⟨ih.1 _ (by omega), ih.1 _ (by omega)⟩,
      fun k => .add (HomologicalComplex.homotopyCofiber.XIsoBiprod (((Kos.cones l).obj (.of (Sh.one.obj A) s)).U a) k (k + 1) rfl) (ih.2 _) (ih.2 _)⟩
end

variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K : Type} [Field K] [NumberField K] {V : Places p K} (e : ℕ)

abbrev root {R : Type} [CommRing R] (x : V.ι → Fin N → R) (a : V.ι × Fin N) : R := ∏ i ∈ .Ici a.2, x a.1 i

variable (V) in
def coef (a : V.ι × Fin N) : ℕ := p ^ (e * (N - a.2)) * V.q a.1 ^ (N - a.2).choose 2

theorem op_eq {R : Type} [CommRing R] {M : ∀ u, LocalMonoidModule N R (V.𝒦 u)} (x u i) : V.op M e x (u, i) = coef V e (u, i) • V.hecke M u (.U N (V.ϖ u) i) - root x (u, i) • 𝟙 _ := by
  simp only [Places.op, coef, root]

attribute [local irreducible] Places.hecke Places.op

theorem pow_le (u) (n : ℕ) : ‖(V.ϖ u ^ n).val‖ ≤ 1 := by rw [Units.val_pow_eq_pow_val, norm_pow]; exact pow_le_one₀ (norm_nonneg _) (Good.ϖ_le u)

theorem hecke_succ {R : Type} [CommRing R] {M : ∀ u, LocalMonoidModule N R (V.𝒦 u)} (h : V.Good M) (u) (a n : ℕ) :
    V.hecke M u (.U N (V.ϖ u) a ^ (n + 1)) = V.hecke M u (.U N (V.ϖ u) a) ≫ V.hecke M u (.U N (V.ϖ u) a ^ n) := by
  have m : IwahoriModuleEnd.U N (V.ϖ u) a ∈ _ := IwahoriModuleEnd.U_mem (Good.ϖ_le u)
  rw [pow_succ', h.hecke_mul (h.act u) m (pow_mem m n)]

variable (N) in
theorem hecke_sum (u) (a n : ℕ) : ∃ (m : ℕ) (g : Fin m → GA K N), ∀ {R : Type} [CommRing R] {M : ∀ u, LocalMonoidModule N R (V.𝒦 u)}, V.Good M → ∃ k : Fin m → ∀ v, Module.End R (M v).M,
    (∀ i, ∃ r ∈ mon _ N, k i u = (M u).A r ∘ₗ (M u).A (dg N a (V.ϖ u ^ n))) ∧
      ∀ f y, ((V.hecke M u (.U N (V.ϖ u) a ^ n)).hom f).1 y = ∑ i, PiTensorProduct.map (k i) (f.1 (y * g i)) := by
  obtain ⟨m, r, hr⟩ := exists_reps (dg N a (V.ϖ u ^ n))
  have l := pow_le u n
  refine ⟨m, fun i => (V.inc u (dg N a (V.ϖ u ^ n) * r i))⁻¹, fun {R _ M} h => ⟨fun i v => (M v).A (V.loc v (V.inc u (dg N a (V.ϖ u ^ n) * r i))),
    fun i => ⟨r i, iwahori_le_monoid (r i).2, (congrArg _ (V.loc_inc ..)).trans (LinearMap.ext ((h.act u).mul _ (stepDiagonal_mem_monoid l) _ (iwahori_le_monoid (r i).2)))⟩, fun f y => ?_⟩⟩
  rw [IwahoriModuleEnd.U_pow (Good.ϖ_le u), h.hecke_eq_op_rightTranslate (h.act u) (IwahoriModuleEnd.U_mem l), IwahoriModuleEnd.U, (h.isAct (h.act u)).op_T (h.fixed f) (stepDiagonal_mem_monoid l) r hr, Finset.sum_apply]
  rfl

theorem word_pow {R : Type} [CommRing R] {M : ∀ u, LocalMonoidModule N R (V.𝒦 u)} (h : V.Good M) (x u a n l) :
    word (root x) (V.op M e x) (.replicate n (u, a) ++ l) = (coef V e (u, a) : R) ^ n • (V.hecke M u (.U N (V.ϖ u) a ^ n) ≫ word (root x) (V.op M e x) l) := by
  have := word_replicate (root x) (U := V.op M e x) (fun n => V.hecke M u (.U N (V.ϖ u) a ^ n)) (op_eq e x u a)
  rw [pow_zero (IwahoriModuleEnd.U ..)] at this
  exact this h.hecke_one (hecke_succ h u a) n l

theorem word_sum (a : Fin N) (z : V.ι → ℕ) (s : List V.ι) : ∃ (l : _) (α : Type) (_ : Fintype α) (g : α → GA K N), ∀ {R : Type} [CommRing R] {M : ∀ u, LocalMonoidModule N R (V.𝒦 u)}, V.Good M → ∀ x,
    ∃ (γ : R) (k : α → ∀ v, Module.End R (M v).M), (∀ i c r, ∀ u ∈ s, HasRankLeModulo c r ((M u).A (dg N a (V.ϖ u ^ z u))) → HasRankLeModulo c r (k i u)) ∧
      ∀ f y, ((word (root x) (V.op M e x) l).hom f).1 y = γ • ∑ i, PiTensorProduct.map (k i) (f.1 (y * g i)) := by
  induction s with
  | nil => exact ⟨[], Unit, inferInstance, fun _ => 1, fun _ _ => ⟨1, fun _ _ => .id, nofun, fun f y => by rw [one_smul, Fintype.sum_unique, mul_one, PiTensorProduct.map_id]; rfl⟩⟩
  | cons u s ih =>
    obtain ⟨l, α, _, g, H⟩ := ih
    obtain ⟨m, g', H'⟩ := hecke_sum N u a (z u)
    refine ⟨.replicate (z u) (u, a) ++ l, α × Fin m, inferInstance, fun i => g i.1 * g' i.2, fun {R _ M} h x => ?_⟩
    obtain ⟨γ, k, rk, E⟩ := H h x
    obtain ⟨k', rk', E'⟩ := H' h
    rw [word_pow e h]
    generalize (Nat.cast _ : R) ^ z u = b
    generalize V.hecke M u _ = S at E' ⊢
    generalize word (root x) (V.op M e x) l = T at E ⊢
    refine ⟨b * γ, fun i v => k i.1 v ∘ₗ k' i.2 v, fun i c r => List.forall_mem_cons.2 ⟨fun t => ?_, fun v m t => (rk i.1 c r v m t).comp (k' i.2 v) .id⟩, fun f y => ?_⟩
    · obtain ⟨w, -, eq⟩ := rk' i.2
      dsimp only; rw [eq]; exact t.comp .id (k i.1 u ∘ₗ (M u).A w)
    · have ap {W : Rep.{0} R (GA K N)} (S T : W ⟶ W) (f) : (b • (S ≫ T)).hom f = b • T.hom (S.hom f) := rfl
      rw [ap, mul_smul, Fintype.sum_prod_type]
      refine congrArg (b • ·) ((E _ y).trans (congrArg _ (Finset.sum_congr rfl fun i _ => ?_)))
      rw [E']
      simp only [map_sum, PiTensorProduct.map_comp, LinearMap.comp_apply, mul_assoc]

variable {R : ℕ → Type} [∀ n, CommRing (R n)] {M M' : ∀ (i : StageIndex₂) u, LocalMonoidModule N (R i.1) (V.𝒦 u)} (x : ∀ i : StageIndex₂, V.ι → Fin N → R i.1)

theorem isSlope_of {ι : Type} (Z : ∀ i : StageIndex₂, Kos ι (Rep.{0} (R i.1) (GA K N))) (c : ∀ i : StageIndex₂, ι → R i.1) (l : List ι) {u : ℕ} (nul : ∀ i, ∀ a ∈ l, IsNullHomotopicOperator (Z i) a)
    (dvd : ∀ i, (l.map (c i)).prod ∣ (u : R i.1)) (h : ∀ b : ℕ, ∃ r, ∀ i : StageIndex₂, WordFactorsDegreewise (compactInductionFunctor (R i.1) V.set (V.J N)) (Z i) (p ^ b) r (c i) l) : IsSlope p V.set u fun i => (Z i).C := by
  refine fun k => ⟨_, V.isCompactOpenSubgroupAt_J, fun b => (h b).imp fun r h i => ?_⟩
  obtain ⟨W, W', κ, sm, rk, f, g, eq⟩ := h i k
  obtain ⟨F, ⟨t⟩, hF⟩ := word_htpy (c i) l (nul i)
  obtain ⟨d, hd⟩ := exists_eq_mul_left_of_dvd (dvd i)
  refine ⟨W, W', κ, sm, rk, d • f, g, d • t.hom _ _, d • t.hom _ _, ?_⟩
  have := t.comm k
  rw [hF, eq, dNext_eq t.hom (i' := k + 1) rfl, prevD_eq t.hom (j' := k - 1) (sub_add_cancel k 1), HomologicalComplex.smul_f_apply, HomologicalComplex.id_f] at this
  rw [← Nat.cast_smul_eq_nsmul (R i.1), hd, mul_smul, this, Linear.smul_comp, Linear.smul_comp, Linear.comp_smul, smul_add, smul_add, add_comm, add_comm (d • (_ ≫ t.hom _ _)), add_assoc]

variable (M) in
def Cpt (a : ℕ) (z : V.ι → ℕ) : Prop := ∀ (b : ℕ) u, ∃ r, ∀ i, HasRankLeModulo (p ^ b) r ((M i u).A (dg N a (V.ϖ u ^ z u)))

theorem exists_word (a : Fin N) (z) {c : ℕ} (hx : ∀ i u a, x i u a ∣ p ^ c) : ∃ (l : List _) (b : ℕ), (∀ i, (l.map (root (x i))).prod ∣ ((p ^ b : ℕ) : R i.1)) ∧
    ∀ {M : ∀ (i : StageIndex₂) u, LocalMonoidModule N (R i.1) (V.𝒦 u)}, (∀ i, V.Good (M i)) → Cpt M a z →
      ∀ b : ℕ, ∃ r, ∀ i : StageIndex₂, WordFactorsDegreewise (compactInductionFunctor (R i.1) V.set (V.J N)) ((Kos.cones Finset.univ.toList).obj (V.ops (M i) e (x i))) (p ^ b) r (root (x i)) l := by
  obtain ⟨l, α, _, g, H⟩ := word_sum (V := V) e a z Finset.univ.toList
  refine ⟨l, (l.map fun a => ∑ _i ∈ .Ici a.2, c).sum, fun i => ?_, fun h cp b => ?_⟩
  · clear H
    rw [Nat.cast_pow]
    induction l with
    | nil => exact one_dvd _
    | cons a l ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, pow_add, ← Finset.prod_pow_eq_pow_sum]
      exact mul_dvd_mul (Finset.prod_dvd_prod_of_dvd _ _ fun _ _ => hx ..) ih
  choose r hr using cp b
  refine ⟨_, fun i => WordFactorsDegreewise.cones (r := Fintype.card α * ∏ u, r u) (Fac.one ?_ ((h i).ops_U e (x i))) _⟩
  obtain ⟨γ, k, rk, E⟩ := H (h i) (x i)
  exact fac_of_sum (part V.set) (Lc.continuous_part _) (fun _ => by simp [ArtinAllFields.Cx.part_part]) V.isCompactOpenSubgroupAt_J.at_ V.isCompactOpenSubgroupAt_J.compact V.isCompactOpenSubgroupAt_J.isOpen .rfl (h i).near_one _ g γ
    (fun j => PiTensorProduct.map (k j)) (fun j => .tensor fun u => rk j _ _ u (by simp) (hr u i)) E

variable (h : ∀ i, V.Good (M i))
include h

theorem isSlope_test {a : Fin N} {z} (cp : Cpt M a z) {c : ℕ} (hx : ∀ i u a, x i u a ∣ p ^ c) : ∃ b : ℕ, IsSlope p V.set (p ^ b) fun i => V.test (M i) e (x i) :=
  have ⟨l, b, d, H⟩ := exists_word e x a z hx
  ⟨b, (isSlope_of _ _ l (fun _ a _ => isNullHomotopicOperator_koszul_cones a) d (H h cp) :)⟩

theorem isSlope_cone (h' : ∀ i, V.Good (M' i)) {a : Fin N} {z} (cp : Cpt M a z) (cp' : Cpt M' a z) {c : ℕ} (hx : ∀ i u a, x i u a ∣ p ^ c)
    {φ : ∀ (i : StageIndex₂) u, (M i u).M →ₗ[R i.1] (M' i u).M} (hφ : ∀ i u, ∀ g ∈ mon _ N, φ i u ∘ₗ (M i u).A g = (M' i u).A g ∘ₗ φ i u) :
    ∃ b : ℕ, IsSlope p V.set (p ^ b) fun i => mappingCone (V.map e (x i) (φ i)) := by
  obtain ⟨l, b, d, H⟩ := exists_word e x a z hx
  choose f _ hf using fun i => (h i).map_eq e (x i) (h' i) (hφ i)
  have := isSlope_of (V := V) (fun i => coneOf ((Kos.cones Finset.univ.toList).map (f i))) _ l (fun i a _ => .iso (cones_coneOf (f i) _).some (isNullHomotopicOperator_koszul_cones a)) d fun b =>
    have ⟨_, s⟩ := H h cp b
    have ⟨_, t⟩ := H h' cp' b
    ⟨_, fun i => (s i).cone (t i) _⟩
  exact ⟨b, (congrArg (IsSlope p V.set (p ^ b)) (funext fun i => congrArg (mappingCone ·) (hf i))).mpr this⟩

theorem isSlope_cones {r : V.ι → ℕ} (rk : ∀ c i u, HasRankLeModulo c (r u) (.id : Module.End (R i.1) (M i u).M)) (l) :
    IsSlope p V.set 1 fun i => ((Kos.cones l).obj (V.ops (M i) e (x i))).C := by
  refine isSlope_of _ 0 [] nofun (fun _ => one_dvd _) fun b => ⟨_, fun i => WordFactorsDegreewise.cones (r := ∏ u, r u) (Fac.one ?_ ((h i).ops_U e (x i))) l⟩
  have := HasRankLeModulo.tensor (rk (p ^ b) i)
  rw [PiTensorProduct.map_id] at this
  exact ⟨_, _, 𝟙 (V.rep (M i)), (h i).near_one.and (h i).near_one, this, 𝟙 _, 𝟙 _, by rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp, word]⟩

theorem isTest_cones (fr : ∀ i u, Module.Free (R i.1) (M i u).M) (sm : ∀ u, ∀ᶠ g in nhds 1, ∀ i w, ∃ y, (M i u).A g w = w + p • y) (l) :
    Sh.IsTest p V.set fun i => ((Kos.cones l).obj (V.ops (M i) e (x i))).C := by
  choose n hn using fun u => basis_lev.mem_iff.1 (sm u)
  obtain ⟨U, op, hU⟩ : ∃ U : Subgroup (GA K N), IsOpen (U : Set (GA K N)) ∧ ∀ g ∈ U, ∀ u, V.loc u g ∈ lev _ N (n u) := by
    refine ⟨⨅ u, (lev _ N (n u)).comap (V.loc u), Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_, fun g => Subgroup.mem_iInf.1⟩
    rw [Subgroup.coe_iInf]
    exact Filter.iInter_mem.2 fun u => (V.continuous_loc u).tendsto' 1 1 (map_one _) (basis_lev.mem (n u))
  have co := V.isCompactOpenSubgroupAt_J (N := N)
  have (i : StageIndex₂) : IsInducedFromSmooth (compactInductionFunctor (R i.1) V.set (V.J N)) p (·.1 ∈ V.J N ⊓ U) (V.ind (M i)) :=
    ⟨_, (h i).isSm_rep, .of_basis (Basis.piTensorProduct fun u => Module.Free.chooseBasis (R i.1) (M i u).M), fun g m => by
      rw [(h i).rep_apply]; exact tensor_mod fun u => hn u (hU _ (U.inv_mem m.2) u) i, ⟨.refl _⟩⟩
  exact ⟨⟨_, fun i => ((this i).cones _ l).1⟩, _, V.J N ⊓ U, co, ⟨co.compact.inter_right (U.isClosed_of_isOpen op), co.isOpen.inter (op.preimage (Lc.continuous_part _)),
    fun j m => co.at_ j m.1⟩, fun i => ((this i).cones _ l).2⟩

end ArtinAllFields.EF.An.SmallSlope
