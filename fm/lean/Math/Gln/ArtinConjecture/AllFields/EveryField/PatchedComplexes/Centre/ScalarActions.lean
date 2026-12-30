import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.KoszulBaseChange
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedFieldDefs
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical TensorProduct
namespace ArtinAllFields.EF.Sh.CentralScalarChains
open CategoryTheory CochainComplex An.KosBC MonoidalCategory
variable {R G H ι : Type} [CommRing R] [Group G] [Group H] {V : RepCochainComplex R G} {F F' : ∀ n, V.X n → V.X n} {t c c' : R} {g g' : G}

theorem exists_hom {A B : Rep.{0} R G} (f : A →ₗ[R] B) (h : ∀ g x, f (A.ρ g x) = B.ρ g (f x)) : ∃ φ : A ⟶ B, ∀ x, φ.hom x = f x :=
  ⟨Rep.ofHom ⟨f, fun g => LinearMap.ext (h g)⟩, fun _ => rfl⟩

theorem hom_ext {A B : Rep.{0} R G} {f g : A ⟶ B} (h : ∀ x, f.hom x = g.hom x) : f = g := by ext x; exact h x

variable (V F) in
def IsNullHomotopyWitness (h : ∀ n, V.X (n + 1) ⟶ V.X n) : Prop := ∀ n x, F (n + 1) x = (V.d n _).hom ((h n).hom x) + (h (n + 1)).hom ((V.d _ _).hom x)

variable (V F) in
def IsNullHomotopic : Prop := ∃ h, IsNullHomotopyWitness V F h

namespace IsNullHomotopic
theorem congr (h : IsNullHomotopic V F) (e : ∀ n x, F' n x = F n x) : IsNullHomotopic V F' := by rwa [funext₂ e]
theorem zero (e : ∀ n x, F n x = 0) : IsNullHomotopic V F := ⟨0, by simp [IsNullHomotopyWitness, e]⟩

theorem add : IsNullHomotopic V F → IsNullHomotopic V F' → IsNullHomotopic V fun n x => F n x + F' n x := fun ⟨h, e⟩ ⟨h', e'⟩ => ⟨h + h', fun n x => by
  change F _ x + F' _ x = (V.d n _).hom ((h n).hom x + (h' n).hom x) + ((h _).hom _ + (h' _).hom _)
  rw [e, e', map_add]; abel⟩

theorem comp (f : V ⟶ V) : IsNullHomotopic V F → IsNullHomotopic V fun n x => (f.f n).hom (F n x) := fun ⟨h, e⟩ => ⟨fun n => h n ≫ f.f n, fun n x => by
  simp only [e n, map_add]
  exact congrArg (· + _) (congrArg (·.hom ((h n).hom x)) (f.comm n (n + 1)).symm)⟩

theorem smul (c : R) : IsNullHomotopic V F → IsNullHomotopic V fun n x => c • F n x := comp (c • 𝟙 V)

theorem rho (z : ∀ a, g * a = a * g) (h : IsNullHomotopic V F) : IsNullHomotopic V fun n x => (V.X n).ρ g (F n x) := by
  choose f e using fun n => exists_hom ((V.X n).ρ g) fun a x => by simp only [← Module.End.mul_apply, ← map_mul, z]
  exact (h.comp ⟨f, fun i j _ => hom_ext fun x => by simp [e, Rep.hom_comm_apply]⟩).congr fun _ _ => (e ..).symm

theorem htpy : IsNullHomotopic V F → ∃ φ : V ⟶ V, Nonempty (Homotopy φ 0) ∧ ∀ n x, (φ.f n).hom x = F n x := fun ⟨h, e⟩ => by
  refine ⟨_, ⟨Homotopy.nullHomotopy' fun i j (r : j + 1 = i) => (V.XIsoOfEq r).inv ≫ h j⟩, fun n => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Homotopy.nullHomotopicMap'_f (c := .up ℤ) (k₂ := n) (k₀ := n + 1 + 1) rfl rfl]
  exact fun x => (add_comm _ _).trans (e n x).symm
end IsNullHomotopic

variable (V t c g) in
def Acts : Prop := IsNullHomotopic V fun n x => t • ((V.X n).ρ g x - c • x)

theorem Acts.strict (h : ∀ n x, (V.X n).ρ g x = c • x) : Acts V t c g := IsNullHomotopic.zero (by simp [h])

theorem Acts.dvd (h : Acts V t c g) {t'} : t ∣ t' → Acts V t' c g := fun ⟨a, e⟩ => (h.smul a).congr fun _ _ => by rw [e, mul_comm, mul_smul]

theorem Acts.mul (z : ∀ a, g * a = a * g) (h : Acts V t c g) (h' : Acts V t c' g') : Acts V t (c * c') (g * g') :=
  ((h'.rho z).add (h.smul c')).congr fun _ _ => by simp only [map_mul, map_smul, map_sub, Module.End.mul_apply]; module

theorem Acts.inv (z : ∀ a, g * a = a * g) {c : Rˣ} (h : Acts V t c g) : Acts V t ↑c⁻¹ g⁻¹ :=
  ((h.rho (g := g⁻¹) fun a => Commute.inv_left (z a)).smul (-↑c⁻¹)).congr fun _ _ => by
    simp only [map_smul, map_sub, Representation.inv_self_apply]
    match_scalars <;> simp [mul_left_comm _ t, mul_comm _ t]

theorem one_ind {M : Rep.{0} R G} {a b : ∀ n, (one.obj M).X n → (one.obj M).X n} (h : ∀ x : M, a 0 x = b 0 x) (n x) : a n x = b n x := by
  obtain rfl | ne := eq_or_ne n 0
  exacts [h x, (subsingleton M ne).elim _ _]

section
variable [TopologicalSpace H] [IsTopologicalGroup H] {𝔅 : Set (H × G × R)} {b : H}

theorem ind_rho (z : ∀ a, b * a = a * b) (m : (b, g, c) ∈ 𝔅) {M : Rep.{0} R G} (f : indSub 𝔅 M) (a) : f.1 (b⁻¹ * a) = c • M.ρ g (f.1 a) := by
  simpa [← z] using (f.2.1 _ m (b⁻¹ * a)).symm

theorem Acts.ind (h : Acts V t c g) (z : ∀ a, b * a = a * b) (m : (b, g, c') ∈ 𝔅) : Acts ((onComplexes (ind 𝔅)).obj V) t (c' * c) b := by
  obtain ⟨h, e⟩ := h.smul c'
  refine ⟨fun n => (Sh.ind 𝔅).map (h n), fun n (f : indSub 𝔅 _) => Subtype.ext (funext fun a => .trans ?_ (e n (f.1 a)))⟩
  change t • (f.1 (b⁻¹ * a) - (c' * c) • f.1 a) = _
  simp only [ind_rho z m]; module
end

def IsKoszulNullHomotopic (A : Kos ι (Rep.{0} R G)) (F : ∀ n, A.C.X n → A.C.X n) : Prop :=
  ∃ h, IsNullHomotopyWitness A.C F h ∧ ∀ i n x, (h n).hom (((A.U i).f _).hom x) = ((A.U i).f _).hom ((h n).hom x)

variable {A : Kos ι (Rep.{0} R G)}

theorem IsKoszulNullHomotopic.cone {F} (h : IsKoszulNullHomotopic A F) (k : ι) {F' : ∀ n, (mappingCone (A.U k)).X n → (mappingCone (A.U k)).X n}
    (e : ∀ n x, F' n (E _ n x) = E _ n (F _ x.1, F _ x.2)) : IsKoszulNullHomotopic ((Kos.cone k).obj A) F' := by
  obtain ⟨h, w, c⟩ := h
  choose H eH using fun n => exists_hom ((E (A.U k) n).toLinearMap ∘ₗ (-(h (n + 1)).hom.toLinearMap).prodMap (h n).hom.toLinearMap ∘ₗ (E (A.U k) _).symm.toLinearMap)
    fun g => (E _ _).surjective.forall.2 fun x => by simp [ρ_E, Rep.hom_comm_apply]
  refine ⟨H, fun n => (E (A.U k) _).surjective.forall.2 fun x => ?_, fun i n => (E (A.U k) _).surjective.forall.2 fun x => ?_⟩ <;> dsimp only [Kos.cone]
  · simp [e, eH, d_E, w _, c]
    rw [← map_add, Prod.mk_add_mk]; congr 2; abel
  · simp [eH, map_E, c]

theorem koszulNullHomotopic_U (k : ι) : ∀ l, k ∈ l → IsKoszulNullHomotopic ((Kos.cones l).obj A) fun n => ((((Kos.cones l).obj A).U k).f n).hom
  | _ :: l, .tail j m => (koszulNullHomotopic_U k l m).cone j fun _ _ => map_E _ _ _ _ _ (Kos.comm _ _ _) _
  | _ :: l, .head _ => by
    suffices ∀ A : Kos ι (Rep.{0} R G), IsKoszulNullHomotopic ((Kos.cone k).obj A) fun n => ((((Kos.cone k).obj A).U k).f n).hom from this _
    intro A
    choose H eH using fun n => exists_hom ((E (A.U k) n).toLinearMap ∘ₗ LinearMap.inl R _ _ ∘ₗ LinearMap.snd R _ _ ∘ₗ (E (A.U k) (n + 1)).symm.toLinearMap)
      fun g => (E _ _).surjective.forall.2 fun x => by simp [ρ_E]
    refine ⟨H, fun n => (E (A.U k) _).surjective.forall.2 fun x => ?_, fun i n => (E (A.U k) _).surjective.forall.2 fun x => ?_⟩ <;> dsimp only [Kos.cone]
    · simp [eH, d_E, map_E, ← map_add]
    · simp [eH, map_E]

theorem map_lift {M M' : Type} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] (f : M →ₗ[R] M') {u : ι → Module.End R M}
    {u' : ι → Module.End R M'} (h : ∀ i x, u' i (f x) = f (u i x)) (P : FreeAlgebra R ι) (x) : FreeAlgebra.lift R u' P (f x) = f (FreeAlgebra.lift R u P x) := by
  induction P using FreeAlgebra.induction generalizing x <;> simp [*]

variable (A) in
abbrev evalOperators (n : ℤ) : FreeAlgebra R ι →ₐ[R] Module.End R (A.C.X n) := FreeAlgebra.lift R fun i => ((A.U i).f n).hom.toLinearMap

abbrev aug : FreeAlgebra R ι →ₐ[R] R := FreeAlgebra.lift R 0

theorem nul_evalU_sub_aug_smul (h : ∀ k, IsNullHomotopic A.C fun n => ((A.U k).f n).hom) (P : FreeAlgebra R ι) :
    IsNullHomotopic A.C (fun n x => evalOperators A n P x - aug P • x) ∧ ∀ F, IsNullHomotopic A.C F → IsNullHomotopic A.C fun n x => evalOperators A n P (F n x) := by
  induction P using FreeAlgebra.induction with
  | grade0 r => exact ⟨.zero (by simp), fun _ h => (h.smul r).congr (by simp)⟩
  | grade1 k => exact ⟨(h k).congr (by simp), fun _ h => (h.comp (A.U k)).congr (by simp)⟩
  | mul P Q a b => exact ⟨((a.2 _ b.1).add (a.1.smul (aug Q))).congr fun _ _ => by simp; module, fun _ h => (a.2 _ (b.2 _ h)).congr (by simp)⟩
  | add P Q a b => exact ⟨(a.1.add b.1).congr fun _ _ => by simp; module, fun _ h => ((a.2 _ h).add (b.2 _ h)).congr (by simp)⟩

variable [Fintype ι]

theorem acts_kos (P : FreeAlgebra R ι) (e : aug P = t * c) (h : ∀ n x, evalOperators A n P x = t • (A.C.X n).ρ g x) : Acts (kos.obj A) t c g := by
  have step (A : Kos ι (Rep.{0} R G)) (k) (h : ∀ n x, evalOperators A n P x = t • (A.C.X n).ρ g x) (n) :
      ∀ x, evalOperators ((Kos.cone k).obj A) n P x = t • ((mappingCone (A.U k)).X n).ρ g x := (E (A.U k) n).surjective.forall.2 fun x => by
    have a : evalOperators ((Kos.cone k).obj A) n P (E (A.U k) n (x.1, 0)) = E (A.U k) n (evalOperators A _ P x.1, 0) :=
      map_lift ((E (A.U k) n).toLinearMap ∘ₗ LinearMap.inl R _ _) (fun _ _ => (map_E _ _ _ _ _ (A.comm _ _) _).trans (by simp)) P _
    have b : evalOperators ((Kos.cone k).obj A) n P (E (A.U k) n (0, x.2)) = E (A.U k) n (0, evalOperators A _ P x.2) :=
      map_lift ((E (A.U k) n).toLinearMap ∘ₗ LinearMap.inr R _ _) (fun _ _ => (map_E _ _ _ _ _ (A.comm _ _) _).trans (by simp)) P _
    rw [ρ_E, ← (E (A.U k) n).map_smul, ← x.fst_add_snd, (E (A.U k) n).map_add, LinearMap.map_add, a, b, ← (E (A.U k) n).map_add]
    simp [h]
  have key (l) : ∀ n x, evalOperators ((Kos.cones l).obj A) n P x = t • (((Kos.cones l).obj A).C.X n).ρ g x := by
    induction l with
    | nil => exact h
    | cons k l ih => exact step _ k ih
  exact (nul_evalU_sub_aug_smul (A := (Kos.cones Finset.univ.toList).obj A) (fun k => (koszulNullHomotopic_U k _ (by simp)).imp fun _ => And.left) P).1.congr fun n x => by rw [key, e, smul_sub, mul_smul]; rfl

theorem IsKoszulNullHomotopic.acts (h : IsKoszulNullHomotopic A fun n x => t • ((A.C.X n).ρ g x - c • x)) : Acts (kos.obj A) t c g := by
  suffices ∀ l, IsKoszulNullHomotopic ((Kos.cones l).obj A) fun n x => t • ((((Kos.cones l).obj A).C.X n).ρ g x - c • x) from (this _).imp fun _ => And.left
  intro l
  induction l with
  | nil => exact h
  | cons k l ih =>
    refine ih.cone k (F' := fun n x => t • (((mappingCone (((Kos.cones l).obj A).U k)).X n).ρ g x - c • x)) fun n x => ?_
    rw [ρ_E, ← map_smul, ← map_sub, ← map_smul]; rfl

variable {M : Rep.{0} R G} (U : ι → (M ⟶ M)) (s : ι → R)

theorem Acts.tensor (h : Acts V t c g) (e : ∀ y, M.ρ g y = y) (k) :
    Acts (kos.obj ((Kos.ofNat (Φ := onComplexes (tensorRight M)) (fun a => ((tensoringRight _).map (U a)).mapHomologicalComplex _) k s).obj V)) t c g := by
  obtain ⟨h, w⟩ := h
  refine IsKoszulNullHomotopic.acts ⟨fun n => h n ▷ M, fun n (x : V.X _ ⊗[R] M) => ?_, fun i n (x : V.X _ ⊗[R] M) => ?_⟩
  · suffices t • (TensorProduct.map ((V.X _).ρ g) (M.ρ g) - c • 1) = (V.d n (n + 1)).hom.toLinearMap.rTensor M ∘ₗ (h n).hom.toLinearMap.rTensor M +
      (h (n + 1)).hom.toLinearMap.rTensor M ∘ₗ (V.d _ _).hom.toLinearMap.rTensor M from LinearMap.congr_fun this x
    exact TensorProduct.ext' fun x y => by simp [e, ← TensorProduct.add_tmul, ← w n x, TensorProduct.smul_tmul', ← TensorProduct.sub_tmul]
  · suffices (h n).hom.toLinearMap.rTensor M ∘ₗ ((U i).hom.toLinearMap.lTensor _ - s i • 1) =
      ((U i).hom.toLinearMap.lTensor _ - s i • 1) ∘ₗ (h n).hom.toLinearMap.rTensor M from LinearMap.congr_fun this x
    exact TensorProduct.ext' (by simp)

variable (c g) in
def IsPoly : Prop := ∃ P : FreeAlgebra R ι, aug P = c ∧ ∀ y, FreeAlgebra.lift R (fun a => ((U a).hom.toLinearMap - s a • 1 : Module.End R M)) P y = M.ρ g y

variable {U s} in
theorem IsPoly.tensor (h : IsPoly c g U s) (e : ∀ n x, (V.X n).ρ g x = x) (k) :
    Acts (kos.obj ((Kos.ofNat (Φ := onComplexes (tensorRight M)) (fun a => ((tensoringRight _).map (U a)).mapHomologicalComplex _) k s).obj V)) t c g := by
  obtain ⟨P, rfl, h⟩ := h
  refine (acts_kos (t := 1) P (one_mul _).symm fun n (x : V.X n ⊗[R] M) => ?_).dvd (one_dvd t)
  suffices FreeAlgebra.lift R (fun i => ((U i).hom.toLinearMap.lTensor _ - s i • 1 : Module.End R (V.X n ⊗[R] M))) P =
    (1 : R) • TensorProduct.map ((V.X _).ρ g) (M.ρ g) from LinearMap.congr_fun this x
  refine TensorProduct.ext' fun x y => ?_
  rw [one_smul, TensorProduct.map_tmul, e, ← h]
  exact map_lift (TensorProduct.mk R _ _ x) (by simp [TensorProduct.tmul_sub]) P y

end ArtinAllFields.EF.Sh.CentralScalarChains
