import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.PartBaseChange
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.Algebra
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.EigenvectorBaseChange
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Ex.ExchangeJoin
open CategoryTheory IsLocalRing Function HomologicalComplex OrdinaryComplexParts ArtinAllFields.CyclicPatchedModules
open ArtinAllFields.OperatorCalculus (Htpy tens)
variable {A T B B' H K : Type} {Ω : Type*} [CommRing A] [CommRing T] [CommRing B] [CommRing B'] [CommRing H] [Field K] {P Q : CyclicPatchedModules.Cx B} {i j : ℤ}

theorem cls_zero (z : P.cycles i) : (P.homologyπ i).hom z = 0 ↔ ∃ u, (P.d (i - 1) i).hom u = (P.iCycles i).hom z :=
  ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (ShortComplex.exact_of_g_is_cokernel (.mk _ _ (P.toCycles_comp_homologyπ (i - 1) i))
    (P.homologyIsCokernel _ _ (by simp))) z).trans (exists_congr fun u => by
      rw [← P.toCycles_i]; exact ((ModuleCat.mono_iff_injective (P.iCycles i)).1 inferInstance).eq_iff.symm)

theorem homologyMap_eq_zero_iff {f : P ⟶ Q} : homologyMap f i = 0 ↔ ∀ y, (P.d i (i + 1)).hom y = 0 → ∃ u, (Q.d (i - 1) i).hom u = (f.f i).hom y := by
  have k (y) : (P.d i (i + 1)).hom y = 0 ↔ ∃ z, (P.iCycles i).hom z = y := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (ShortComplex.exact_of_f_is_kernel (.mk _ _ (P.iCycles_d i (i + 1))) (P.cyclesIsKernel _ _ (by simp))) y
  simp only [k, forall_exists_index, forall_apply_eq_imp_iff]
  rw [← cancel_epi (P.homologyπ i), homologyπ_naturality, Limits.comp_zero, ModuleCat.hom_ext_iff, LinearMap.ext_iff]
  exact forall_congr' fun z => (cls_zero _).trans (exists_congr fun u => Eq.congr_right congr($(cyclesMap_i f i).hom z))


theorem homologyMap_tens_eq_zero_of_flat {φ : B →+* B'} (fl : φ.Flat) {f : P ⟶ P} (h : homologyMap f i = 0) : homologyMap ((tens φ).cx.map f) i = 0 := by
  algebraize [φ]
  refine homologyMap_eq_zero_iff.2 fun y c => ?_
  obtain ⟨y, rfl⟩ := (Module.Flat.lTensor_exact B' (LinearMap.exact_subtype_ker_map (P.d i (i + 1)).hom) y).1 c
  show (f.f i).hom.lTensor B' (LinearMap.lTensor B' (Submodule.subtype _) y) ∈ LinearMap.range ((P.d (i - 1) i).hom.lTensor B')
  clear c
  induction y with
  | zero => simp
  | tmul a x => exact (homologyMap_eq_zero_iff.1 h x x.2).elim fun u e => ⟨a ⊗ₜ u, congrArg (a ⊗ₜ ·) e⟩
  | add _ _ a b => rw [map_add, map_add]; exact add_mem a b

theorem homologyMap_eq_zero_of_retract {φ : B →+* B'} {r : B' →+* B} (e : ∀ a, r (φ a) = a) {f : P ⟶ P} (h : homologyMap ((tens φ).cx.map f) i = 0) : homologyMap f i = 0 := by
  let := φ.toAlgebra
  let l : B' →ₗ[B] B := ⟨r.toAddMonoidHom.toAddHom, fun a x => (r.map_mul (φ a) x).trans (congrArg (· * r x) (e a))⟩
  let s (k) : TensorProduct B B' (P.X k) →ₗ[B] P.X k := TensorProduct.lift (LinearMap.lsmul B _ ∘ₗ l)
  have k : (P.d (i - 1) i).hom ∘ₗ s _ = s _ ∘ₗ (P.d (i - 1) i).hom.lTensor B' := TensorProduct.ext' fun _ _ => (P.d _ _).hom.map_smul ..
  refine homologyMap_eq_zero_iff.2 fun y c => ?_
  obtain ⟨u, b⟩ := homologyMap_eq_zero_iff.1 h (OrdinaryComplexParts.up φ P i y) ((congrArg (OrdinaryComplexParts.up φ P _) c).trans (map_zero _))
  exact ⟨s _ u, (LinearMap.congr_fun k u).trans ((congrArg (s i) b).trans (show r 1 • (f.f i).hom y = _ by simp))⟩

theorem homologyMap_op_eq_zero_of_eqv {X Y : OrdinaryComplexParts B Ω} (e : X.Eqv Y) {T} (h : homologyMap (X.op T) j = 0) : homologyMap (Y.op T) j = 0 := by
  obtain ⟨a, b, -, l⟩ := e.act
  rw [← act_single, (l _).some.homologyMap_eq, act_single, homologyMap_comp, homologyMap_comp, h, Limits.zero_comp, Limits.comp_zero]

theorem flat_quot {ρ : A →+* B} (fl : ρ.Flat) {I : Ideal A} {f : B →+* B'} (su : Surjective f) (k : RingHom.ker f = I.map ρ) :
    ∃ φ : _ →+* B', φ.Flat ∧ φ.comp (Ideal.Quotient.mk I) = f.comp ρ := by
  algebraize [ρ]
  have h : (algebraMap (A ⧸ I) (B ⧸ I.map (algebraMap A B))).Flat :=
    RingHom.flat_algebraMap_iff.2 (.of_linearEquiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I).toLinearEquiv)
  let e := (Ideal.quotEquivOfEq k.symm).trans (f.quotientKerEquivOfSurjective su)
  exact ⟨_, h.comp (.of_bijective (f := e.toRingHom) e.bijective), rfl⟩

section
variable {R : Type*} {E Θ : Type} [Ring R] [Ring E] [Algebra B' E] [CommRing Θ] (θ : R →+* Θ)

theorem compress (C : R →+ E) {s : Finset Ω} {x : Ω → B'} {t : Ω → R} (one : C 1 = 1) (mul : ∀ a b, C a * C b = ∑ i ∈ s, x i • C (a * t i * b)) {u}
    (un : IsUnit (C u)) (z : ∀ k, θ k = 0 → C (u * k * u) = 0) : (∀ a b, θ a = θ b → C a = C b) ∧ ∀ a b, C (a * b) = C a * C b := by
  have eq (a b) (h : θ a = θ b) : C a = C b := by
    rw [← sub_eq_zero, ← map_sub, ← un.mul_right_eq_zero, ← un.mul_left_eq_zero, mul, Finset.sum_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [smul_mul_assoc, mul, Finset.sum_eq_zero fun k _ => ?_, smul_zero]
    have := z (t i * (a - b) * t k) (by simp [h])
    simp only [mul_assoc] at this ⊢
    rw [this, smul_zero]
  refine ⟨eq, fun a b => ?_⟩
  rw [← one_mul (C (a * b)), ← one, mul, mul]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (eq _ _ (by simp only [map_mul, map_one]; ring))

theorem scalars [IsLocalRing B] {ι : A →+* T} {N 𝔮 ρ g} {π : B →+* H} (nb : IsNbhd ι N 𝔮 ρ π g) (f : B →+* B') (G : T →+* E)
    (comm : ∀ a, G (ι a) = f (ρ a) • 1) (z : ∀ t ∈ N, G t = 0)
    (un : ∀ m (x : Fin m → B) (t : Fin m → T), ∑ i, π (x i) * g (t i) = 1 → IsUnit (∑ i, f (x i) • G (t i))) {s y} (e : g s = π y) : G s = f y • 1 := by
  obtain ⟨C, _, j, π', g', inj, a, rfl⟩ : ∃ (C : Type) (_ : CommRing C) (j : C →+* E) (π' : B' →+* C) (g' : T →+* C),
      Injective j ∧ (∀ x, j (π' x) = x • 1) ∧ j.comp g' = G := by
    let S := Subring.centralizer (Set.range G)
    exact ⟨Subring.center S, inferInstance, S.subtype.comp (Subring.subtype _),
      ((algebraMap B' E).codRestrict S fun x _ _ => (Algebra.commutes x _).symm).codRestrict (Subring.center S)
        fun x => Subring.mem_center_iff.2 fun y => Subtype.ext (Algebra.commutes x y.1).symm,
      (G.codRestrict S fun x => Set.forall_mem_range.2 fun y => ((Commute.all y x).map G).eq).codRestrict (Subring.center S)
        fun x => Subring.mem_center_iff.2 fun y => Subtype.ext (y.2 _ ⟨x, rfl⟩).symm,
      Subtype.val_injective.comp Subtype.val_injective, Algebra.algebraMap_eq_smul_one, rfl⟩
  obtain ⟨m, x, t, o, k⟩ := nb.loc
  rw [← sub_eq_zero, ← (un m x t o).mul_right_eq_zero]
  simpa [a] using congrArg j (k C (π'.comp f) g' (fun r => inj ((comm r).trans (a _).symm)) (fun t m => inj ((z t m).trans j.map_zero.symm)) s y e)

theorem scalars' [IsLocalRing B] {ι : A →+* T} {N J 𝔮 ρ g} {π : B →+* H} (nb : IsNbhd ι N 𝔮 ρ π g) (f : B →+* B') (C : R →+* E) {γ : T →+* Θ} (k : RingHom.ker γ = J)
    (l : N ≤ J) (eq : ∀ a b, θ a = θ b → C a = C b) (sec : ∀ t, ∃ q, θ q = γ t) (base : ∀ a, ∃ q, θ q = γ (ι a) ∧ C q = f (ρ a) • 1)
    (un : ∀ m (x : Fin m → B) (t : Fin m → T) (q : Fin m → R), (∀ i, θ (q i) = γ (t i)) → ∑ i, π (x i) * g (t i) = 1 → IsUnit (∑ i, f (x i) • C (q i))) :
    (∀ q y a b, γ b * θ q = γ a → IsUnit (g b) → g b * π y = g a → C q = f y • 1) ∧ ∀ y ∈ germ π g J, (0 : E) = f y • 1 := by
  choose s hs using sec
  let G : T →+* E := .mk' ⟨⟨fun t => C (s t), (eq _ _ (by simp [hs])).trans C.map_one⟩, fun a b => (eq _ _ (by simp [hs])).trans (C.map_mul (s a) (s b))⟩
    fun a b => (eq _ _ (by simp [hs])).trans (C.map_add (s a) (s b))
  have z (t) (m : t ∈ J) : G t = 0 := (eq _ _ ((hs t).trans (Eq.trans (k.ge m) θ.map_zero.symm))).trans C.map_zero
  have key {t y} := scalars (s := t) (y := y) nb f G (fun a => (base a).elim fun q k => (eq _ _ ((hs _).trans k.1.symm)).trans k.2) (fun t m => z t (l m))
    fun m x t => un m x t _ fun _ => hs _
  obtain ⟨χ, e⟩ : ∃ χ : H →+* E, ∀ y, χ (π y) = f y • 1 := ⟨_, fun y => (π.liftOfSurjective_comp_apply nb.surj ⟨(algebraMap B' E).comp f, fun y m =>
    (Algebra.algebraMap_eq_smul_one _).trans ((key (g.map_zero.trans (Eq.symm m))).symm.trans G.map_zero)⟩ y).trans (Algebra.algebraMap_eq_smul_one _)⟩
  have c (t) : χ (g t) = C (s t) := (nb.surj (g t)).elim fun y h => by rw [← h, e]; exact (key h.symm).symm
  refine ⟨fun q y a b t u v => (u.map χ).mul_left_cancel ?_, fun y m => ?_⟩
  · rw [← e, ← map_mul, v, c, c, ← map_mul]; exact eq _ _ (by simpa [hs])
  · exact ((Ideal.map_le_iff_le_comap (K := RingHom.ker χ)).2 (fun t m => (c t).trans (z t m)) m).symm.trans (e y)
end

theorem val_act {X : OrdinaryComplexParts B Ω} (c : Vec X.X j) (z) : c.val (X.act z) = ∑ T ∈ z.support, z T * c.val (X.op T) := by simp [Vec.val, act_apply]
theorem vec_apply_eq_zero_of_mem_boundary (c : Vec P j) {x} (h : x ∈ boundary₂ P ⊥ j) : c.ℓ x = 0 := (mem_boundaries_bot_iff₄.1 h).elim fun y e => e ▸ LinearMap.congr_fun c.cocyc y

variable [IsLocalRing B] {X : OrdinaryComplexParts B Ω} {e : Ω →₀ B} (m : X.Part e)

variable (j) in
def hm : (X.X ⟶ X.X) →ₗ[B] Module.End B (m.P.homology j) where
  toFun F := (homologyMap (m.ι ≫ F ≫ m.π) j).hom
  map_add' _ _ := by simp
  map_smul' a F := by
    rw [Linear.smul_comp, Linear.comp_smul]
    exact congrArg ModuleCat.Hom.hom (ShortComplex.homologyMap_smul ((shortComplexFunctor _ _ j).map (m.ι ≫ F ≫ m.π)) a)

theorem hm_eq (F) : hm j m F = (homologyMap (m.ι ≫ F ≫ m.π) j).hom := rfl
theorem homotopyMatrix_one : hm j m (𝟙 _) = 1 := by rw [hm_eq, Category.id_comp, m.ιπ.some.homologyMap_eq, homologyMap_id]; rfl
theorem homotopyMatrix_mul (F G) : hm j m F * hm j m G = hm j m (G ≫ X.act e ≫ F) := by simp only [hm_eq, homologyMap_comp, ← m.πι.some.homologyMap_eq]; rfl
theorem hm_eq_zero_of_homologyMap_eq_zero {F} (h : homologyMap F j = 0) : hm j m F = 0 := by simp [hm_eq, homologyMap_comp, h]
theorem isUnit_hm₂ {F} (_ : IsIso (m.ι ≫ F ≫ m.π)) : IsUnit (hm j m F) :=
  (Module.End.isUnit_iff _).2 (asIso (homologyMap (m.ι ≫ F ≫ m.π) j)).toLinearEquiv.bijective

theorem exists_ringHom_hm [Ring Ω] (hom : ∃ f : Ω →+* CategoryTheory.End X.X, ⇑f = X.op) {𝔓 : Subring Ω} (sp : ∀ T ∈ e.support, T ∈ 𝔓) (θ : 𝔓 →+* H) {u : 𝔓} (un : IsUnit (hm j m (X.op u)))
    (z : ∀ k, θ k = 0 → homologyMap (X.op (u * k * u)) j = 0) :
    ∃ C : 𝔓 →+* Module.End B (m.P.homology j), (∀ a, C a = hm j m (X.op a)) ∧ ∀ a b, θ a = θ b → C a = C b := by
  obtain ⟨f, k⟩ := hom
  have ad (a b) : X.op (a + b) = X.op a + X.op b := k ▸ f.map_add a b
  have mu (a b) : X.op (a * b) = X.op b ≫ X.op a := k ▸ f.map_mul a b
  let C : 𝔓 →+ Module.End B (m.P.homology j) := .mk' (fun a => hm j m (X.op a)) fun a b => by simp [ad]
  have o : C 1 = 1 := (congrArg (hm j m) (k ▸ f.map_one : X.op 1 = 𝟙 _)).trans (homotopyMatrix_one m)
  obtain ⟨a, b⟩ := compress θ C (s := e.support.attach) (x := fun T => e T.1) (t := fun T => ⟨_, sp _ T.2⟩) o (fun a b => (homotopyMatrix_mul ..).trans (by
    rw [act_eq, ← Finset.sum_attach]; simp [C, mu, Preadditive.sum_comp, Preadditive.comp_sum])) un fun k h => hm_eq_zero_of_homologyMap_eq_zero m (z k h)
  exact ⟨.mk' ⟨⟨C, o⟩, b⟩ C.map_add, fun _ => rfl, a⟩

theorem hasVal_of_homologyMap_eq_smul {F : P ⟶ P} {a : B} (h : (homologyMap F j).hom = a • 1) : HasVal ⊥ j F a := fun y c => by
  have s : homologyMap (a • 𝟙 P) j = a • homologyMap (𝟙 P) j := ShortComplex.homologyMap_smul ((shortComplexFunctor _ _ j).map (𝟙 P)) a
  exact mem_boundaries_bot_iff₄.2 ((homologyMap_eq_zero_iff (f := F - a • 𝟙 P)).1 (by rw [homologyMap_sub, s, homologyMap_id, sub_eq_zero]; exact ModuleCat.hom_ext h) y (cyc_bot.1 c))

theorem part_above (bd : ∃ b, ∀ i > b, Subsingleton (X.X.X i)) (ac : ∀ i > j, cyc m.P ⊥ i ≤ boundary₂ m.P ⊥ i) (lt : j < i) : Subsingleton (m.P.X i) := by
  obtain ⟨b, bd⟩ := bd
  have nak {i} (h : ∀ x, x ∈ boundary₂ m.P (maximalIdeal B) i) : Subsingleton (m.P.X i) :=
    subsingleton_of_forall_eq 0 fun x => (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ ⊤ (m.ff i).1.fg_top (fun x _ => sup_le (m.min _ _) le_rfl (h x))
      (maximalIdeal_le_jacobson _)).le trivial
  obtain ⟨n, l⟩ : ∃ n : ℕ, b < i + n := ⟨(b - i).toNat + 1, by omega⟩
  induction n generalizing i with
  | zero =>
    refine nak fun x => ?_
    simpa [(bd i (by omega)).elim ((m.ι.f i).hom x) 0] using Compression₂.map_cyc (Compression₂.htpy m.ιπ (maximalIdeal B) i) (show x ∈ cyc _ _ _ from m.min _ _ ⟨x, rfl⟩)
  | succ n ih => exact nak fun x => Submodule.mem_sup_left (mem_boundaries_bot_iff₄.1 (ac i lt (cyc_bot.2 ((ih (i := i + 1) (by omega) (by omega)).elim _ _))))

variable {𝔓 : Set Ω} {val : Ω → B}

theorem part_cyclic (top : Subsingleton (m.P.X (j + 1))) (sc : ∀ T ∈ 𝔓, HasVal ⊥ j (m.ι ≫ X.op T ≫ m.π) (val T)) {κ : B →+* K} (k : RingHom.ker κ = maximalIdeal B) {Y}
    (ev : (X.bc κ).Eqv Y) {c : Vec Y.X j} {z} (pr : c.IsProj (Y.act z)) (sp : ∀ T ∈ z.support, T ∈ 𝔓 ∧ c.val (Y.op T) = κ (val T)) : ∃ v : m.P.X j, ∀ x, ∃ a : B, a • v = x := by
  obtain ⟨ι, π, -, -, h⟩ := ev.retract (m.part_homotopic_baseChange κ).1 (m.part_homotopic_baseChange κ).2
  have d (a b) : dif ((tens κ).cx.obj m.P) a b = 0 := up_ext fun x => up_small k.ge (m.min a b ⟨x, rfl⟩)
  have cy (x) : x ∈ cyc ((tens κ).cx.obj m.P) ⊥ j := cyc_bot.2 (LinearMap.congr_fun (d _ _) x)
  have bo {x} (h : x ∈ boundary₂ ((tens κ).cx.obj m.P) ⊥ j) : x = 0 := (mem_boundaries_bot_iff₄.1 h).elim fun y e => e ▸ LinearMap.congr_fun (d _ _) y
  have o : c.val (Y.act z) = 1 := (InductionComplexes.proj_pair pr c.cyc c.cocyc).trans (by rw [c.one, one_mul])
  have id : (((tens κ).cx.map m.ι ≫ (X.bc κ).act z ≫ (tens κ).cx.map m.π).f j).hom = LinearMap.id := up_ext fun x => by
    refine Eq.trans ?_ (one_smul K _)
    rw [← o, val_act, Finset.sum_smul]
    simp only [comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [act_apply (X.bc κ), map_sum]
    refine Finset.sum_congr rfl fun T t => ?_
    have := up_small k.ge (m.min _ _ (mem_boundaries_bot_iff₄.1 (sc T (sp T t).1 x (cyc_bot.2 (top.elim _ _)))))
    rw [map_sub, sub_eq_zero, LinearMap.map_smulₛₗ] at this
    rw [map_smul, mul_smul, (sp T t).2]; exact congrArg (z T • ·) this
  have gen (x) : c.ℓ ((ι.f j).hom x) • (π.f j).hom c.v = x := by
    obtain ⟨a, b, e⟩ := pr.eq
    refine Eq.trans ?_ ((sub_eq_zero.1 (bo (Compression₂.map_cyc (Compression₂.htpy (h z) ⊥ j) (cy x)))).trans (LinearMap.congr_fun id x))
    have z₁ : (Y.X.d j (j + 1)).hom ((ι.f j).hom x) = 0 := cyc_bot.1 (hom_cyc ι (cy x))
    have z₂ (y) : (π.f j).hom ((Y.X.d (j - 1) j).hom y) = 0 := bo (hom_apply_mem_boundaries₃ π (mem_boundaries_bot_iff₄.2 ⟨y, rfl⟩))
    simp only [comp_f, e, ModuleCat.hom_comp, ModuleCat.hom_add, ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smulRight_apply, map_add,
      map_smul, z₁, z₂, map_zero, add_zero]
  obtain ⟨_, _⟩ := m.ff j
  let := κ.toAlgebra
  rw [← finrank_le_one_iff, ← Module.finrank_baseChange (R := K)]
  exact finrank_le_one (R := K) ((π.f j).hom c.v) fun x => ⟨_, gen x⟩

theorem part_ann {a : B} (h : ∀ x, a • x ∈ boundary₂ m.P ⊥ j) (un : Unital 𝔓 val e) {χ : B →+* H} {Y} (ev : (X.bc χ).Eqv Y) {c : Vec Y.X j}
    (v : ∀ T ∈ 𝔓, c.val (Y.op T) = χ (val T)) : χ a = 0 := by
  obtain ⟨ι, π, -, k, -⟩ := ev.retract (m.part_homotopic_baseChange χ).1 (m.part_homotopic_baseChange χ).2
  have b : χ a • (π.f j).hom c.v ∈ boundary₂ _ ⊥ j := up_ind ((boundary₂ _ ⊥ j).comap (χ a • LinearMap.id))
    (fun x => (mem_boundaries_bot_iff₄.1 (h x)).elim fun y e => mem_boundaries_bot_iff₄.2 ⟨OrdinaryComplexParts.up χ _ _ y, (congrArg (OrdinaryComplexParts.up χ _ _) e).trans (LinearMap.map_smulₛₗ ..)⟩) _
  have u : IsUnit (c.val (Y.act (emap χ e))) := by
    rw [val_act, Finset.sum_congr rfl fun T t => by rw [v T ((un.map χ).supp T t)]]; exact (un.map χ).unit
  have z := vec_apply_eq_zero_of_mem_boundary c (hom_apply_mem_boundaries₃ ι b)
  have eq := vec_apply_eq_zero_of_mem_boundary c (Compression₂.map_cyc (Compression₂.htpy k ⊥ j) (cyc_bot.2 c.cyc))
  rw [map_smul, map_smul] at z
  rw [LinearMap.sub_apply, map_sub, sub_eq_zero] at eq
  rw [← u.mul_left_eq_zero, Vec.val, ← eq]; exact z

theorem resolves_of {I : Ideal B} (bd : ∃ b, ∀ i > b, Subsingleton (X.X.X i)) (un : Unital 𝔓 val e) (ac : ∀ i ≠ j, IsUnit (0 : Module.End B (m.P.homology i)))
    (sc : ∀ T ∈ 𝔓, hm j m (X.op T) = val T • 1) (kill : ∀ a ∈ I, (0 : Module.End B (m.P.homology j)) = a • 1) {κ : B →+* K} (k : RingHom.ker κ = maximalIdeal B) {Y}
    (ev : (X.bc κ).Eqv Y) (line : ∃ (c : Vec Y.X j) (z : _), c.IsProj (Y.act z) ∧ ∀ T ∈ z.support, T ∈ 𝔓 ∧ c.val (Y.op T) = κ (val T)) {χ : B →+* H} (l : RingHom.ker χ = I) {Y'}
    (ev' : (X.bc χ).Eqv Y') (occ : ∃ c : Vec Y'.X j, ∀ T ∈ 𝔓, c.val (Y'.op T) = χ (val T)) : ∃ val', X.Resolves e j I val' ∧ ∀ T ∈ 𝔓, val' T = val T := by
  replace ac (i) (ne : i ≠ j) : cyc m.P ⊥ i ≤ boundary₂ m.P ⊥ i := fun y c => by
    simpa using hasVal_of_homologyMap_eq_smul (F := 𝟙 m.P) (a := 0) ((subsingleton_of_zero_eq_one (isUnit_zero_iff.1 (ac i ne))).elim _ _) y c
  have top (i) := part_above (i := i) m bd fun i l => ac i l.ne'
  obtain ⟨c, z, pr, sp⟩ := line
  obtain ⟨c', occ⟩ := occ
  obtain ⟨v, gen⟩ := part_cyclic m (top _ (lt_add_one j)) (fun T t => hasVal_of_homologyMap_eq_smul (sc T t)) k ev pr sp
  have cy : v ∈ cyc m.P ⊥ j := cyc_bot.2 ((top _ (lt_add_one j)).elim _ _)
  have ex (T) : ∃ a, HasVal ⊥ j (m.ι ≫ X.op T ≫ m.π) a ∧ (T ∈ 𝔓 → a = val T) := by
    by_cases t : T ∈ 𝔓
    · exact ⟨_, hasVal_of_homologyMap_eq_smul (sc T t), fun _ => rfl⟩
    obtain ⟨a, e⟩ := gen ((m.ι ≫ X.op T ≫ m.π).f j v)
    refine ⟨a, fun y _ => ?_, fun h => (t h).elim⟩
    obtain ⟨b, rfl⟩ := gen y
    rw [map_smul, ← e, smul_comm, sub_self]; exact zero_mem _
  choose val' a b using ex
  refine ⟨val', ⟨m, ⟨m.ff, top, ⟨fun i l => ac i l.ne', v, cy, fun y _ => (gen y).imp fun a e => by simp [e], fun a => ⟨fun h => ?_, fun h => ?_⟩⟩,
    fun i l => ac i l.ne⟩, a⟩, b⟩
  · exact l.le (part_ann m (fun x => (gen x).elim fun b e => by rw [← e, smul_comm]; exact Submodule.smul_mem _ _ h) un ev' occ)
  · simpa using hasVal_of_homologyMap_eq_smul (F := (0 : m.P ⟶ m.P)) (j := j) (a := a) (by rw [homologyMap_zero]; exact kill a h) v cy

theorem _root_.ArtinAllFields.EF.RankInduction₂.Ex.Unital.congr {𝔐 θ} (h : Unital 𝔐 θ e) {κ : B →+* K} (k : RingHom.ker κ = maximalIdeal B) (l : 𝔐 ⊆ 𝔓) (eq : ∀ T ∈ 𝔐, κ (θ T) = κ (val T)) :
    Unital 𝔓 val e := by
  refine ⟨fun T m => l (h.supp T m), not_not.1 fun n => (h.unit.map κ).ne_zero (Eq.trans ?_ (k.ge n))⟩
  simp only [Finsupp.linearCombination_apply, map_finsuppSum]
  exact Finsupp.sum_congr fun T m => by simp [eq T (h.supp T m)]

theorem unit_sum {𝔐 θ} (pr : ∀ z, Unital 𝔐 θ z → IsIso (m.ι ≫ X.act z ≫ m.π)) {κ : B →+* K} (k : RingHom.ker κ = maximalIdeal B) {n} {F : Fin n → (X.X ⟶ X.X)}
    {a : Fin n → K} (x : Fin n → B) (h : ∀ i, ∃ z : Ω →₀ B, (∀ T ∈ z.support, T ∈ 𝔐) ∧ X.act z = F i ∧ κ (Finsupp.linearCombination B θ z) = a i)
    (u : ∑ i, κ (x i) * a i ≠ 0) : IsUnit (∑ i, x i • hm j m (F i)) := by
  choose z s e v using h
  have := isUnit_hm₂ (j := j) m (pr (∑ i, x i • z i) ⟨(Finsupp.supported B B 𝔐).sum_smul_mem _ fun i _ => s i, not_not.1 fun n => u (by simpa [v] using k.ge n)⟩)
  simpa [← e, OrdinaryComplexParts.act] using this

end ArtinAllFields.EF.RankInduction₂.Ex.ExchangeJoin
