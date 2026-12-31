import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.OrientedSpheres
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.FreeResolutions
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Function
open scoped Classical TensorProduct
open ArtinSoluble.Z.K hiding ExactAt cob
namespace ArtinAllFields.SphereSpectrum.PoincareDuality₃
open Ch
variable {p : ℕ} [Fact p.Prime] {I J : Type} [SmallCategory I] [SmallCategory J]

theorem exists_pushout {X W U : Cx p I} {D : ℕ} (r : ∀ i, W.M i →ₗ[ZMod p] X.M i) (c : ∀ i, W.M i →ₗ[ZMod p] U.M i) (hr : IsMap (𝟭 I) W X 0 fun i => r i)
    (hc : IsMap (𝟭 I) W U (-D) fun i => c i) (q : ∀ i, IsQuasiIsomorphism (r i)) :
    ∃ (Z : Cx p I) (a : ∀ i, X.M i → Z.M i) (b : ∀ i, U.M i → Z.M i), IsMap (𝟭 I) X Z 0 a ∧ IsMap (𝟭 I) U Z D b ∧ (∀ i, IsQuasiIsomorphism (b i)) ∧
      Null (𝟭 I) W Z 0 fun i w => a i (r i w) - b i (c i w) := by
  have dr (i x) : d (r i x) = r i (d x) := hr.comm i x
  have dc (i x) : d (c i x) = c i (d x) := hc.comm i x
  have nr {i j} (φ : i ⟶ j) (x) : r j (W.map φ x) = X.map φ (r i x) := hr.nat φ x
  have nc {i j} (φ : i ⟶ j) (x) : c j (W.map φ x) = U.map φ (c i x) := hc.nat φ x
  obtain ⟨dg, hd, hX⟩ : ∃ _ : ∀ i, DifferentialGrading (X.M i × U.M i × W.M i),
      (∀ i (z : X.M i × U.M i × W.M i), d z = (d z.1 + r i z.2.2, d z.2.1 - c i z.2.2, -d z.2.2)) ∧
      ∀ i n (z : X.M i × U.M i × W.M i), z ∈ DifferentialGrading.X n ↔ z.1 ∈ DifferentialGrading.X n ∧ z.2.1 ∈ DifferentialGrading.X (n - D) ∧ z.2.2 ∈ DifferentialGrading.X (n - 1) :=
    ⟨fun i => ⟨.mk' (fun z => (d z.1 + r i z.2.2, d z.2.1 - c i z.2.2, -d z.2.2)) fun _ _ => by ext <;> simp <;> abel,
      fun n => .prod (DifferentialGrading.X n) (.prod (DifferentialGrading.X (n - D)) (DifferentialGrading.X (n - 1)))⟩, fun _ _ => rfl, fun _ _ _ => .rfl⟩
  have is (i) : IsDifferentialGraded (ZMod p) (X.M i × U.M i × W.M i) := by
    have x := X.isDG i; have u := U.isDG i; have w := W.isDG i
    refine { d_smul := ZMod.map_smul d, smul_mem := fun r _ _ m => ZMod.smul_mem m r, dd := by simp [hd, x.dd, u.dd, w.dd, dr, dc], d_mem := ?a, neg := ?b, internal := ?c }
    case c =>
      refine internal_of_part (fun n => ⟨((x.part n).prodMap ((u.part (n - D)).prodMap (w.part (n - 1)))).toAddMonoidHom, fun k z m => ?_⟩) fun S h z => ?_
      · rw [hX] at m
        by_cases e : k = n <;> simp [x.part_apply _ m.1, u.part_apply _ m.2.1, w.part_apply _ m.2.2, e]
      · have a : ∀ z, (z, 0, 0) ∈ S := x.induct (fun n z m => h n (by simpa [hX])) fun _ _ a b => by simpa using add_mem a b
        have b : ∀ z, (0, z, 0) ∈ S := u.induct (fun n z m => h (n + D) (by simpa [hX])) fun _ _ a b => by simpa using add_mem a b
        have c : ∀ z, (0, 0, z) ∈ S := w.induct (fun n z m => h (n + 1) (by simpa [hX])) fun _ _ a b => by simpa using add_mem a b
        simpa [Prod.mk_zero_zero] using add_mem (a z.1) (add_mem (b z.2.1) (c z.2.2))
    case b =>
      intro n l; ext z
      simp [hX, x.neg n l, u.neg (n - D) (by omega), w.neg (n - 1) (by omega), Prod.ext_iff]
    case a =>
      simp only [hX, hd]
      intro n z m
      exact ⟨add_mem (x.d_mem m.1) (by simpa using hr.deg i m.2.2), sub_mem (sub_right_comm n D 1 ▸ u.d_mem m.2.1) (hc.deg i m.2.2), neg_mem (w.d_mem m.2.2)⟩
  have dm (Y : Cx p I) {i j} (φ : i ⟶ j) {n y} (m : y ∈ DifferentialGrading.X n) : Y.map φ y ∈ DifferentialGrading.X n := by simpa using (Y.isHom φ).deg m
  refine ⟨⟨fun i => X.M i × U.M i × W.M i, is, fun φ => (X.map φ).prodMap ((U.map φ).prodMap (W.map φ)),
    fun φ => ⟨fun n z => by simp +contextual [hX, dm], by simp [hd, Cx.d_map, nr, nc]⟩, by simp [Cx.map_id], by simp [Cx.map_comp]⟩,
    fun _ z => (z, 0, 0), fun _ z => (0, z, 0), ⟨⟨by simp, fun i n z m => by simpa [hX], by simp⟩, by simp [hd]⟩,
    ⟨⟨by simp, fun i n z m => by simpa [hX], by simp⟩, by simp [hd]⟩, fun i => ⟨?_, ?_⟩,
    fun _ z => (0, 0, z), ⟨by simp, fun i n z m => by simpa [hX], by simp⟩, by simp [hd]⟩
  · rintro u ⟨x, v, w⟩ - e
    simp only [hd, Prod.mk.injEq, neg_eq_zero] at e
    obtain ⟨z, rfl⟩ := (q i).1 w (-x) e.2.2 (by simpa [neg_eq_iff_add_eq_zero] using e.1)
    exact ⟨v - c i z, by simpa [dc] using e.2.1⟩
  · rintro ⟨x, v, w⟩ e
    simp only [hd, Prod.mk_eq_zero, neg_eq_zero] at e
    obtain ⟨z, rfl⟩ := (q i).1 w (-x) e.2.2 (by simpa [neg_eq_iff_add_eq_zero] using e.1)
    obtain ⟨w, y, a, b⟩ := (q i).2 (x + r i z) (by simpa [dr] using e.1)
    exact ⟨v - c i (z - w), (y, 0, z - w), by simpa [dc, a] using e.2.1, by ext <;> simp [hd, a, b] <;> abel⟩

variable [StableData p] [Stable p]

theorem rigid_zigzag {u : I ⥤ J} {T X : Cx p J} {S W U : Cx p I} {t : Lift T} {x : Lift X} {s : Lift S} {w : Lift W} {v : Lift U} {D : ℕ} {a r c e f}
    (fT : T.Free) (fS : S.Free) (sa : Sph u s t 0 a) (sr : Sph (𝟭 I) w (x.comap u) 0 r) (q : ∀ i, IsQuasiIsomorphism (r i)) (sc : Sph (𝟭 I) w v (-D) c)
    (surj : ∀ n h, IsMap (𝟭 I) S U n h → ∃ g g', IsMap (𝟭 J) T X (n + D) g ∧ IsMap (𝟭 I) S W (n + D) g' ∧ (∀ i y, r i (g' i y) = g _ (a i y)) ∧
      Null (𝟭 I) S U n fun i y => h i y - c i (g' i y))
    (inj : ∀ n g, IsMap (𝟭 J) T X n g → ∃ g', IsMap (𝟭 I) S W n g' ∧ (∀ i y, r i (g' i y) = g _ (a i y)) ∧
      (Null (𝟭 I) S U (n - D) (fun i y => c i (g' i y)) → Null (𝟭 J) T X n g))
    (top : ∀ h, IsMap (𝟭 I) S U (e - D) h → Sph (𝟭 I) s v (e - D) h) (m : IsMap (𝟭 J) T X e f) : Sph (𝟭 J) t x e f := by
  obtain ⟨Z, α, β, mα, mβ, qβ, sq⟩ := exists_pushout (X := X.comap u) (U := U) sr.isMap.lm sc.isMap.lm sr.isMap sc.isMap q
  have sβ := v.sph_target mβ qβ
  have key {n g'} {g : ∀ j, T.M j → X.M j} (m : IsMap (𝟭 I) S W n g') (k : ∀ i y, r i (g' i y) = g _ (a i y)) :
      Null (𝟭 I) S Z n fun i y => α i (g _ (a i y)) - β i (c i (g' i y)) := (m.comp_null (n := n) sq).congr fun i y => by rw [← k]; rfl
  refine (Stable.kan I J).rigid fT fS sa (x.sph_comap u) (sr.cancel_source q mα ((sc.post (n := 0) sβ).of_null sq)) (fun n _ h mh => ?_) (fun n _ g mg z => ?_) m ?_
  · obtain ⟨n, rfl⟩ : ∃ k : ℤ, n = k + D := ⟨n - D, by simp⟩
    obtain ⟨h', m', z⟩ := fS.exists_lift (u := 𝟭 I) (e := n) mβ qβ mh
    obtain ⟨g, g', mg, mg', k, z'⟩ := surj _ _ m'
    exact ⟨g, mg, ((z.plus (z'.comp mβ)).sub (key mg' k)).congr fun i y => by simp [mβ.map_sub]⟩
  · obtain ⟨g', m', k, l⟩ := inj n g mg
    exact l (fS.null_of_comp (u := 𝟭 I) (n := n) mβ qβ (m'.comp sc.isMap) ((z.sub (key m' k)).congr fun _ _ => sub_sub_cancel ..))
  · obtain ⟨g', m', k, -⟩ := inj _ _ m
    exact ((top _ (m'.comp sc.isMap)).post (n := e) sβ).of_null (key m' k)

theorem sph_of_unit {A : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, Mean p (A i)] [∀ i, Module (ZMod p) (A i)] {S : Cx p I} {s : Lift S} (U : MeanDiagram p A) {ε h}
    (se : Sph (𝟭 I) s (MeanDiagram.const p I (ZMod p)).lift 0 ε) (q : ∀ i, IsQuasiIsomorphism (ε i)) (m : IsMap (𝟭 I) S U.cx 0 h) : Sph (𝟭 I) s U.lift 0 h := by
  obtain ⟨ε, rfl⟩ : ∃ e : ∀ i, S.M i →ₗ[ZMod p] ZMod p, ε = fun i z => e i z := ⟨se.isMap.lm, rfl⟩
  obtain ⟨h, rfl⟩ : ∃ e : ∀ i, S.M i →ₗ[ZMod p] A i, h = fun i z => e i z := ⟨m.lm, rfl⟩
  have this (i) : ∃ z, d z = 0 ∧ ε i z = 1 := let ⟨z, _, a, b⟩ := (q i).2 (1 : ZMod p) rfl; ⟨z, a, b.trans (add_zero _)⟩
  choose o cl one using this
  have key (i) : ∀ z, ε i z • h i (o i) = h i z := by
    refine (S.isDG i).induct (fun n z k => ?_) (by simp +contextual [add_smul])
    obtain rfl | l := eq_or_ne n 0
    · have dz : d z = 0 := by simpa [(S.isDG i).neg (-1) (by simp)] using (S.isDG i).d_mem k
      obtain ⟨y, e⟩ := (q i).1 (ε i z • o i - z) 0 (by simp [ZMod.map_smul, cl, dz]) (show (0 : ZMod p) = ε i _ by simp [one])
      have : h i (d y) = 0 := (m.comm i y).symm
      simpa [e, sub_eq_zero] using this
    · rw [show ε i z = 0 from (Dg.mem_complex_degree_iff.1 (se.isMap.deg i k)).resolve_left (by omega), zero_smul]
      exact ((Dg.mem_complex_degree_iff.1 (m.deg i k)).resolve_left (by omega)).symm
  refine (se.post (n := 0) (MeanDiagram.sph _ U (𝟭 I) (fun i (r : ZMod p) => r • h i (o i)) (fun _ _ _ => add_smul ..) (fun {i j} φ r => ?_) fun _ => IsMean₂.smul.left _)).congr key
  have a : ε j (S.map φ (o i)) = 1 := (se.isMap.nat φ _).trans (one i)
  have b : h j (S.map φ (o i)) = U.map φ (h i (o i)) := m.nat φ _
  rw [← key, a, one_smul] at b
  exact (congrArg _ b).trans (ZMod.map_smul (U.map φ) r _).symm

end ArtinAllFields.SphereSpectrum.PoincareDuality₃
