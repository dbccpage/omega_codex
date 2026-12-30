import Gln.ArtinConjecture.AllFields.PatchedComplexes.PatchedChains.RankOne
import Gln.ArtinConjecture.AllFields.RigidSpaces.ChangeOfCoefficients.Basic
noncomputable section
namespace ArtinAllFields.EF.MC.MainConjecturePropagation.Lw
open CategoryTheory Module _root_.ArtinAllFields.Pat _root_.ArtinAllFields.Pat.RankOne₂
open _root_.ArtinAllFields.CyclicPatchedModules (boundary₂ dif)
open _root_.ArtinAllFields.OperatorCalculus (Coeff tens)
variable {A B : Type} [CommRing A] [CommRing B] {P Y : ArtinAllFields.OperatorCalculus.Cx A} {n : ℤ → ℕ} {k : ℤ} {φ : A →+* B}

theorem mem_nullHomotopic_iff {f : P ⟶ Y} : f ∈ NullMapsInDegree P Y ⊥ k ↔ ∃ a b, f.f k = a ≫ Y.d (k - 1) k + P.d k (k + 1) ≫ b := by
  change (∃ a b, _) ↔ _
  simp only [Submodule.bot_smul, Submodule.mem_bot, sub_sub, sub_eq_zero]
  exact ⟨fun ⟨a, b, e⟩ => ⟨ModuleCat.ofHom a, ModuleCat.ofHom b, ModuleCat.hom_ext e⟩, fun ⟨a, b, e⟩ => ⟨a.hom, b.hom, congr(($e).hom)⟩⟩

theorem coeff_map_mem_nl (C : Coeff φ) {f : P ⟶ Y} (h : f ∈ NullMapsInDegree P Y ⊥ k) : C.cx.map f ∈ NullMapsInDegree _ _ ⊥ k :=
  let ⟨a, b, e⟩ := mem_nullHomotopic_iff.1 h
  mem_nullHomotopic_iff.2 ⟨C.F.map a, C.F.map b, (congrArg C.F.map e).trans (by rw [C.F.map_add, C.F.map_comp, C.F.map_comp]; rfl)⟩

theorem homologyMap_eq_zero_of_mem_nl {f : P ⟶ Y} (h : f ∈ NullMapsInDegree P Y ⊥ k) : HomologicalComplex.homologyMap f k = 0 := by
  obtain ⟨a, b, e⟩ := mem_nullHomotopic_iff.1 h
  have : HomologicalComplex.cyclesMap f k = P.iCycles k ≫ a ≫ Y.toCycles _ k := by simp [← cancel_mono (Y.iCycles k), e]
  simp [← cancel_epi (P.homologyπ k), this]

theorem coeff_basis (C : Coeff φ) {M : ModuleCat A} {r} (b : Basis (Fin r) A M) :
    ∃ c : Basis (Fin r) B (C.F.obj M), (∀ m i, c.repr (ArtinAllFields.OperatorCalculus.CoefficientChange.vec C m) i = φ (b.repr m i)) ∧ ∀ i, c i = ArtinAllFields.OperatorCalculus.CoefficientChange.vec C (b i) := by
  let e : M ≅ .of A (Fin r → A) := b.equivFun.toModuleIso
  obtain ⟨c, h⟩ : ∃ c : Basis (Fin r) B (C.F.obj M), ∀ m i, c.repr (ArtinAllFields.OperatorCalculus.CoefficientChange.vec C m) i = φ (b.repr m i) :=
    ⟨.ofEquivFun (C.F.mapIso e ≪≫ ArtinAllFields.OperatorCalculus.CoefficientChange.free C r).toLinearEquiv, fun m i => (ArtinAllFields.OperatorCalculus.CoefficientChange.form_map C e.hom (.proj i) _).trans (ArtinAllFields.OperatorCalculus.CoefficientChange.form_vec C _ m)⟩
  exact ⟨c, h, fun i => c.ext_elem fun j => by simp [h, Finsupp.single_apply]⟩

theorem rigid_flat (C : Coeff φ) (fl : φ.Flat) (b : ∀ k, Basis (Fin (n k)) A (P.X k)) {𝔠 : Ideal A} {ε : P.X 0 →ₗ[A] A ⧸ 𝔠} (res : IsRes P ε) (dom : Dom P Y)
    {Z} (e : C.cx.obj Y ≅ Z) {f : Z ⟶ Z} (z : f ∈ NullMapsInDegree Z Z ⊥ 0) (k) : f ∈ NullMapsInDegree Z Z ⊥ k := by
  choose c h₁ h₂ using fun k => coeff_basis C (b k)
  obtain ⟨ε', r⟩ := res.flat (Q := C.cx.obj P) fl b c fun i k => by
    change (C.F.map (P.d i k)).hom.toMatrix (c i) (c k) = _
    ext s t
    rw [LinearMap.toMatrix_apply, h₂, ArtinAllFields.OperatorCalculus.CoefficientChange.map_vec, h₁, Matrix.map_apply, LinearMap.toMatrix_apply]; rfl
  obtain ⟨G, _, π, ι, h⟩ := dom
  have dom : Dom (C.cx.obj P) Z := ⟨G, ‹_›, fun g => e.inv ≫ C.cx.map (π g), fun g => C.cx.map (ι g) ≫ e.hom, fun k => by
    simpa [Preadditive.sum_comp, Preadditive.comp_sum] using comp_mem_null_of_right (comp_mem_null_of_left (coeff_map_mem_nl C (h k)) e.hom) e.inv⟩
  refine dom.nl dom fun a b => r.nl (fun x => ?_) k
  obtain ⟨u, v, e⟩ := mem_nullHomotopic_iff.1 (comp_mem_null_of_right (comp_mem_null_of_left z b) a)
  have := r.pos (0 + 1) (by omega)
  rw [e, (ModuleCat.isZero_of_subsingleton _).eq_of_src v 0, Limits.comp_zero, add_zero]
  exact (r.zero _).2 ⟨u x, rfl⟩

theorem exists_id_sub_sum_comp_mem_bdy {G : Type} [Fintype G] (dom : Dom P Y) (top : Subsingleton (Y.X (0 + 1))) {v} {co : P.X 0 →ₗ[A] A} (hv : ∀ y, co y • v = y) (g : G → Y.X 0)
    (sp : ∀ y, ∃ r : G → A, y - ∑ j, r j • g j ∈ boundary₂ Y ⊥ 0) : ∃ t : G → (Y ⟶ P) × (P ⟶ Y), ∀ y, (𝟙 Y - ∑ j, (t j).1 ≫ (t j).2).f 0 y ∈ boundary₂ Y ⊥ 0 := by
  obtain ⟨C, _, π, ι, h⟩ := dom
  choose r sp using sp
  let I (y : Y.X 0) : P ⟶ Y := ∑ c, co ((π c).f 0 y) • ι c
  have hI (y) : (I y).f 0 v = ∑ c, co ((π c).f 0 y) • (ι c).f 0 v := sum_at ..
  have at0 {C : Type} [Fintype C] (π : C → (Y ⟶ P)) (ι : C → (P ⟶ Y)) (y) :
      (𝟙 Y - ∑ c, π c ≫ ι c).f 0 y = y - ∑ c, co ((π c).f 0 y) • (ι c).f 0 v := by
    simp only [← map_smul, hv]; exact congrArg (y - ·) (sum_at ..)
  have key (y) : y - (I y).f 0 v ∈ boundary₂ Y ⊥ 0 := by
    obtain ⟨a, b, e⟩ := mem_nullHomotopic_iff.1 (h 0)
    rw [hI, ← at0, e, (ModuleCat.isZero_of_subsingleton _).eq_of_src b 0, Limits.comp_zero, add_zero]
    exact Submodule.mem_sup_left ⟨a y, rfl⟩
  refine ⟨fun j => (∑ c, r ((ι c).f 0 v) j • π c, I (g j)), fun y => ?_⟩
  obtain ⟨q, hq⟩ : ∃ q : Y.X 0 →ₗ[A] _ ⧸ boundary₂ Y ⊥ 0, ∀ a b, a - b ∈ boundary₂ Y ⊥ 0 ↔ q b = q a :=
    ⟨Submodule.mkQ _, fun _ _ => (Submodule.Quotient.eq _).symm.trans eq_comm⟩
  rw [at0]
  simp only [hq] at key sp ⊢
  rw [← key y, hI y]
  simp only [map_sum, map_smul, key, sum_at, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← sp ((ι c).f 0 v)]
  simp [Finset.smul_sum, smul_smul, mul_comm]

theorem dom_pat_of_eventually_span {I G : Type} [Fintype G] {R : I → Type} [∀ i, CommRing (R i)] [IsLocalRing A] [IsNoetherianRing A] {𝒰 : Ultrafilter I} {x : (∀ i, R i) →+* A}
    (l : IsLim 𝒰 x) {P Y : ∀ i, ArtinAllFields.OperatorCalculus.Cx (R i)} (b : ∀ i k, Basis (Fin (n k)) (R i) ((P i).X k)) {𝔠 : Ideal A} {ε : (pat x P).X 0 →ₗ[A] A ⧸ 𝔠} (res : IsRes _ ε)
    (n0 : n 0 = 1) (dom : ∀ᶠ i in 𝒰, Dom (P i) (Y i)) (top : ∀ i, Subsingleton ((Y i).X (0 + 1)))
    (sp : ∀ᶠ i in 𝒰, ∃ g : G → (Y i).X 0, ∀ y, ∃ r : G → R i, y - ∑ j, r j • g j ∈ boundary₂ (Y i) ⊥ 0) : Dom (pat x P) (pat x Y) := by
  choose v co hv using fun i => exists_coord (b i 0) n0
  obtain ⟨t, h⟩ := Filter.skolem.1 ((dom.and sp).mono fun i ⟨d, g, sp⟩ => exists_id_sub_sum_comp_mem_bdy d (top i) (hv i) g sp)
  let F : (∀ i, Y i ⟶ Y i) →+ (pat x Y ⟶ pat x Y) := .mk' (patchedMap x) fun f g => (tens x).cx.map_add (f := ArtinAllFields.OperatorCalculus.piMap f) (g := ArtinAllFields.OperatorCalculus.piMap g)
  refine ⟨G, ‹_›, fun j => patchedMap x fun i => (t i j).1, fun j => patchedMap x fun i => (t i j).2, fun k => ?_⟩
  have : F ((fun _ => 𝟙 _) - ∑ j, fun i => (t i j).1 ≫ (t i j).2) ∈ NullMapsInDegree _ _ ⊥ k :=
    null_mat.1 (RankOne₂.rigid l b res n0 dom dom (𝔞 := fun _ => ⊥) (fun a z => (congrArg x (funext z)).trans x.map_zero)
      (by simpa only [Pi.sub_apply, Finset.sum_apply] using h)) k
  rw [map_sub, map_sum] at this
  convert this using 2
  · exact ((tens x).cx.map_id _).symm
  · exact Finset.sum_congr rfl fun j _ => ((tens x).cx.map_comp _ _).symm

theorem flat_of_quot {I : Ideal A} {f : A ⧸ I →+* B} (fl : f.Flat) {u : A} (kill : ∀ a ∈ I, a * u = 0) (un : IsUnit (f (Ideal.Quotient.mk I u))) :
    (f.comp (Ideal.Quotient.mk I)).Flat := by
  algebraize [f, f.comp (Ideal.Quotient.mk I)]
  obtain ⟨w, hw⟩ := un.exists_right_inv
  refine Module.Flat.of_forall_isTrivialRelation fun {l a x} e => ?_
  obtain ⟨k, b, y, h₁, h₂⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (f := fun i => Ideal.Quotient.mk I (a i)) (x := x) e
  choose c hc using fun i j => Ideal.Quotient.mk_surjective (b i j)
  refine ⟨k, fun i j => c i j * u, fun j => w * y j, fun i => (h₁ i).trans (Finset.sum_congr rfl fun j _ => ?_), fun j => ?_⟩
  · change f _ * _ = f (Ideal.Quotient.mk I (_ * _)) * (_ * _)
    rw [map_mul, map_mul, hc]; linear_combination -(f (b i j) * y j) * hw
  · simpa [Finset.sum_mul, mul_assoc] using kill (∑ i, a i * c i j) (Ideal.Quotient.eq_zero_iff_mem.1 (by simpa [hc] using h₂ j))

open ArtinSoluble Iwasawa in
theorem flat_tors {p : ℕ} [Fact p.Prime] {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] (g : ℤ_[p] →+* B) {f : Iwasawa A Γ ⧸ tors A Γ →+* B}
    (fl : f.Flat) (un : IsUnit (p : B)) : (f.comp (Ideal.Quotient.mk _)).Flat := by
  have := IsFiniteZpModule.finite_torsion (p := p) (G := Γ)
  have := Fintype.ofFinite (CommGroup.torsion Γ)
  refine flat_of_quot fl (u := ∑ t : CommGroup.torsion Γ, of A t.1) (fun a m => ?_) ?_
  · refine (Ideal.span_le (I := LinearMap.ker (LinearMap.toSpanSingleton (Iwasawa A Γ) _ (∑ t : CommGroup.torsion Γ, of A t.1)))).2 ?_ m
    rintro _ ⟨t, m, rfl⟩
    change (of A t - 1) * _ = 0
    rw [sub_mul, one_mul, sub_eq_zero, Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft ⟨t, m⟩) _ _ fun _ => (map_mul _ _ _).symm
  have e (t : CommGroup.torsion Γ) : Ideal.Quotient.mk (tors A Γ) (of A t.1) = 1 := Ideal.Quotient.eq.2 (of_sub_one_mem_augIdeal t.2)
  rw [map_sum, map_sum]
  simp only [e, map_one, Finset.sum_const, Finset.card_univ, nsmul_one]
  rw [← map_natCast g, PadicInt.unitCoeff_spec (p := p) (Nat.cast_ne_zero.2 Fintype.card_ne_zero), map_mul, map_pow, map_natCast]
  exact ((Units.isUnit _).map g).mul (un.pow _)

end ArtinAllFields.EF.MC.MainConjecturePropagation.Lw
