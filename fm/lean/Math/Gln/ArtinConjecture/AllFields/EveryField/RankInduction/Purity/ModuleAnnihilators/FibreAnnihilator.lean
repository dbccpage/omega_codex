import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Patching
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ModuleAnnihilators
open CategoryTheory Function TensorProduct Polynomial
open Sh (Betti)
open HomologicalComplex (homologyMap)
variable {R k P F V W Z H : Type} [CommRing R] [Field k] [AddCommGroup P] [Module R P] [AddCommGroup F] [Module R F] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup Z] [Module k Z] [AddCommGroup H] {Y : ArtinAllFields.OperatorCalculus.Cx R} {j : ℤ} {u : R} {r : ℤ → ℕ}

theorem lifts [Module R H] [Module.Projective R P] (f : P →ₗ[R] F) (d : H →ₗ[R] F) (h : ∀ x, ∃ y, d y = f x) : ∃ c : P →ₗ[R] H, ∀ x, d (c x) = f x :=
  (Module.projective_lifting_property _ (f.codRestrict (LinearMap.range d) h) d.surjective_rangeRestrict).imp fun _ e x => by
    have := congrArg Subtype.val (LinearMap.congr_fun e x); exact this

theorem exists_inv (w : V →ₗ[k] W) : ∃ γ : W →ₗ[k] V, ∀ x, w (x - γ (w x)) = 0 := by
  obtain ⟨s, e⟩ := lifts (LinearMap.range w).subtype w (·.2)
  obtain ⟨γ, rfl⟩ := s.exists_extend
  exact ⟨γ, fun x => by rw [map_sub, sub_eq_zero]; exact (e ⟨_, x, rfl⟩).symm⟩

def Kills (j : ℤ) (f : Y ⟶ Y) : Prop := ∀ x, (Y.d j (j + 1)).hom x = 0 → ∃ y, (Y.d (j - 1) j).hom y = (f.f j).hom x

theorem kills_iff {f : Y ⟶ Y} : homologyMap f j = 0 ↔ Kills j f := by
  have e₁ : Function.Exact (Y.iCycles j).hom (Y.d j (j + 1)).hom := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (ShortComplex.exact_of_f_is_kernel (.mk _ _ (Y.iCycles_d j (j + 1))) (Y.cyclesIsKernel j (j + 1) (by simp)))
  have e₂ : Function.Exact (Y.toCycles (j - 1) j).hom (Y.homologyπ j).hom := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (ShortComplex.exact_of_g_is_cokernel (.mk _ _ (Y.toCycles_comp_homologyπ (j - 1) j)) (Y.homologyIsCokernel (j - 1) j (by simp)))
  rw [← cancel_epi (Y.homologyπ j), HomologicalComplex.homologyπ_naturality, Limits.comp_zero, ModuleCat.hom_ext_iff, LinearMap.ext_iff]
  simp only [Kills, e₁ _, Set.forall_mem_range]
  exact forall_congr' fun x => (e₂ _).trans (exists_congr fun y => ((ModuleCat.mono_iff_injective (Y.iCycles j)).1 inferInstance).eq_iff.symm.trans
    (Eq.congr (congrArg (·.hom y) (Y.toCycles_i (j - 1) j)) (congrArg (·.hom x) (HomologicalComplex.cyclesMap_i f j))))

theorem dd (i j l x) : (Y.d j l).hom ((Y.d i j).hom x) = 0 := congrArg (·.hom x) (Y.d_comp_d i j l)
theorem d_comm (f : Y ⟶ Y) (i j x) : (Y.d i j).hom ((f.f i).hom x) = (f.f j).hom ((Y.d i j).hom x) := congrArg (·.hom x) (f.comm i j)

theorem exists_parts (h : Betti u Y r) (i j : ℤ) (e : j - 1 = i) : ∃ (n : ℕ) (a : Y.X j →ₗ[R] Y.X i) (b : Y.X (j + 1) →ₗ[R] Y.X j) (s : Y.X j →ₗ[R] Fin (r j) → R)
    (t : (Fin (r j) → R) →ₗ[R] Y.X j), ∀ x, t (s x) = u ^ n • x - (Y.d i j).hom (a x) - b ((Y.d j (j + 1)).hom x) := by
  subst e
  obtain ⟨n, _, ⟨v, rfl⟩, a, b, s, t, m⟩ := h j
  rw [show RingHom.ker (RingHom.id R) = ⊥ from rfl, Submodule.bot_smul, Submodule.mem_bot, sub_eq_zero] at m
  exact ⟨n, v⁻¹.val • a.hom, v⁻¹.val • b.hom, s.hom, v⁻¹.val • t.hom, fun x => by simpa [smul_sub, smul_smul] using congrArg (v⁻¹.val • ·.hom x) m.symm⟩

def NullAt (i j : ℤ) (f : Y ⟶ Y) : Prop := ∃ a b, f.f j = a ≫ Y.d i j + Y.d j (j + 1) ≫ b

theorem NullAt.kills {f : Y ⟶ Y} (h : NullAt (j - 1) j f) : Kills j f := fun x z => let ⟨a, b, e⟩ := h; ⟨a.hom x, by simp [e, z]⟩

theorem NullAt.coeff {i} {f : Y ⟶ Y} (h : NullAt i j f) {g : R →+* k} (C : ArtinAllFields.OperatorCalculus.Coeff g) : NullAt i j (C.cx.map f) :=
  let ⟨a, b, e⟩ := h; ⟨C.F.map a, C.F.map b, (congrArg C.F.map e).trans (by rw [Functor.map_add, Functor.map_comp, Functor.map_comp]; rfl)⟩

theorem NullAt.step (h : Betti u Y r) {f g : Y ⟶ Y} (z : NullAt j (j + 1) g) (k : Kills j f) : ∃ n : ℕ, NullAt (j - 1) j (u ^ n • g ≫ f) := by
  obtain ⟨a', b', z⟩ := z
  obtain ⟨n, a, b, s, t, e⟩ := exists_parts h _ j rfl
  let G := (f.f j).hom ∘ₗ ((g.f j).hom - a'.hom ∘ₗ (Y.d j (j + 1)).hom)
  obtain ⟨c, hc⟩ := lifts (G ∘ₗ t) (Y.d (j - 1) j).hom fun x => k _ (by simp [d_comm g, z, dd])
  refine ⟨n, ModuleCat.ofHom (c ∘ₗ s + (f.f _).hom ∘ₗ (g.f _).hom ∘ₗ a), ModuleCat.ofHom (G ∘ₗ b + u ^ n • (f.f j).hom ∘ₗ a'.hom), ?_⟩
  ext x
  simp [hc, e, G, d_comm f, d_comm g, dd]
  module

theorem kills_of_zero (h : Betti u Y r) (z : r j = 0) (f : Y ⟶ Y) : ∃ n : ℕ, Kills j (u ^ n • f) := by
  obtain ⟨n, a, b, s, t, e⟩ := exists_parts h _ j rfl
  have : s = 0 := LinearMap.ext fun _ => funext fun i => (i.cast z).elim0
  exact ⟨n, fun x c => ⟨a ((f.f j).hom x), .symm (by simpa [this, d_comm f, c, sub_eq_zero] using (e ((f.f j).hom x)).symm)⟩⟩

theorem rel_aeval (s : Y.X j →ₗ[R] F) (m : Module.End R F) (f : End Y)
    (h : ∀ x, (Y.d j (j + 1)).hom x = 0 → ∃ y, m (s x) = s ((f.f j).hom x + (Y.d (j - 1) j).hom y)) (Q : R[X]) (x) (c : (Y.d j (j + 1)).hom x = 0) :
    ∃ y, aeval m Q (s x) = s (((aeval f Q).f j).hom x + (Y.d (j - 1) j).hom y) := by
  induction Q using Polynomial.induction_on with
  | C a => exact ⟨0, by rw [aeval_C, aeval_C, map_zero, add_zero]; exact (s.map_smul a x).symm⟩
  | add Q T a b =>
    obtain ⟨⟨y, a⟩, z, b⟩ := And.intro a b
    have (f g : End Y) : ((f + g).f j).hom x = (f.f j).hom x + (g.f j).hom x := rfl
    exact ⟨y + z, by simp only [map_add, LinearMap.add_apply, a, b, this]; abel⟩
  | monomial n a ih =>
    rw [pow_succ', mul_left_comm]
    generalize C a * X ^ n = Q at ih
    obtain ⟨y, a⟩ := ih
    obtain ⟨z, b⟩ := h (((aeval f Q).f j).hom x + (Y.d (j - 1) j).hom y) (by rw [map_add, dd, d_comm (aeval f Q), c]; simp)
    refine ⟨(f.f _).hom y + z, ?_⟩
    rw [map_mul, map_mul, aeval_X, aeval_X, Module.End.mul_apply, a, b, map_add (Y.d _ _).hom, d_comm f, map_add (f.f j).hom, add_assoc]; rfl

variable [Algebra R k]

variable (R k F P) in
theorem isBaseChange_baseChangeHom [Module.Free R F] [Module.Finite R F] : IsBaseChange k (LinearMap.baseChangeHom R k F P) := by
  convert (isBaseChange R F k).linearMapLeftRight (isBaseChange R P k)
  ext f x
  exact (IsBaseChange.linearMapLeftRightHom_comp_apply (isBaseChange R F k) (TensorProduct.mk R k P 1) f x).symm

theorem extend [Module R V] [IsScalarTower R k V] {ι : F →ₗ[R] V} (bc : IsBaseChange k ι) (φ : P →ₗ[R] F) (τ : P →ₗ[R] k) (h : ∀ x, ι (φ x) = 0 → τ x = 0) :
    ∃ Λ : V →ₗ[k] k, ∀ x, Λ (ι (φ x)) = τ x := by
  obtain ⟨κ, mem, fr⟩ : ∃ κ : Subfield k, (∀ r, algebraMap R k r ∈ κ) ∧ ∀ c ∈ κ, ∃ a b, algebraMap R k a / algebraMap R k b = c :=
    ⟨.closure (algebraMap R k).range, fun r => Subfield.subset_closure ⟨r, rfl⟩, fun c m => by
      rw [Subfield.mem_closure_iff, Subring.closure_eq] at m; simpa using m⟩
  let ψ := (ι ∘ₗ φ).prod τ
  let G := Submodule.span κ (.range ψ)
  have den {z} (m : z ∈ G) : ∃ c x, algebraMap R k c ≠ 0 ∧ ψ x = c • z := by
    induction m using Submodule.span_induction with
    | mem _ m => exact ⟨1, by simpa using m⟩
    | zero => exact ⟨1, 0, by simp⟩
    | add _ _ _ _ a b =>
      obtain ⟨⟨c, x, n, e⟩, c', x', n', e'⟩ := And.intro a b
      exact ⟨c * c', c' • x + c • x', by simp [n, n'], by simp only [map_add, map_smul, e, e']; module⟩
    | smul q z _ ih =>
      obtain ⟨⟨c, x, n, e⟩, a, b, o⟩ := And.intro ih (fr q q.2)
      rw [show q • z = q.1 • z from rfl, ← o]
      by_cases n' : algebraMap R k b = 0
      · exact ⟨1, 0, by simp [n']⟩
      refine ⟨c * b, a • x, by simp [n, n'], ?_⟩
      rw [map_smul, e, mul_smul, ← algebraMap_smul k b, smul_smul (algebraMap R k b), mul_div_cancel₀ _ n', algebraMap_smul, smul_comm]
  have gr (z : G) (o : z.1.1 = 0) : z.1.2 = 0 := by
    obtain ⟨c, x, n, e⟩ := den z.2
    simpa [Algebra.smul_def, n] using (congrArg Prod.snd e).symm.trans (h x ((congrArg Prod.fst e).trans (by simp [o])))
  obtain ⟨γ, e⟩ := exists_inv (LinearMap.fst κ V k ∘ₗ G.subtype)
  let Λ := LinearMap.snd κ V k ∘ₗ G.subtype ∘ₗ γ
  let Λ' : V →ₗ[R] k := ⟨Λ.toAddHom, fun c v => (congrArg Λ (algebraMap_smul k c v).symm).trans ((Λ.map_smul ⟨_, mem c⟩ v).trans (algebraMap_smul k c _))⟩
  refine ⟨bc.lift (Λ' ∘ₗ ι), fun x => ?_⟩
  have o := e ⟨ψ x, Submodule.subset_span ⟨x, rfl⟩⟩
  replace o := gr (_ - _) o
  rw [Submodule.coe_sub, Prod.snd_sub, sub_eq_zero] at o
  exact (bc.lift_eq _ _).trans o.symm

theorem exists_form (h : Betti u Y r) (T : P →ₗ[R] (Y ⟶ Y)) (τ : P →ₗ[R] k)
    (nil : ∀ x (Q : R[X]) (n e : ℕ), Q.map (algebraMap R k) = X ^ n → Kills j (u ^ e • aeval (A := End Y) (u ^ e • T x) Q) → τ x = 0) :
    ∃ Λ : Module.End k (k ⊗[R] Y.X j) →ₗ[k] k, (∀ x, Λ (((T x).f j).hom.baseChange k) = τ x) ∧
      ∀ f : Module.End k _, (∀ x, (Y.d j (j + 1)).hom.baseChange k x = 0 → ∃ y, (Y.d (j - 1) j).hom.baseChange k y = f x) → Λ f = 0 := by
  obtain ⟨n, s, e, w, t, de, cy⟩ : ∃ (n : ℕ) (s : Y.X j →ₗ[R] Fin (r j) → R) (e : (Fin (r j) → R) →ₗ[R] Y.X j) (w : (Fin (r j) → R) →ₗ[R] Fin (r (j + 1)) → R)
      (t : _ →ₗ[R] _), (Y.d j (j + 1)).hom ∘ₗ e = t ∘ₗ w ∧ ∀ x, (Y.d j (j + 1)).hom x = 0 → w (s x) = 0 ∧ ∃ y, e (s x) = u ^ n • x - (Y.d (j - 1) j).hom y := by
    obtain ⟨n, a, b, s, t, e⟩ := exists_parts h _ j rfl
    obtain ⟨n', a', b', s', t', e'⟩ := exists_parts h j (j + 1) (by omega)
    exact ⟨n' + n, s, u ^ n' • t - a' ∘ₗ (Y.d j _).hom ∘ₗ t, s' ∘ₗ (Y.d j _).hom ∘ₗ t, t', LinearMap.ext (by simp [e', dd]),
      fun x c => ⟨by simp [e, c, dd], u ^ n' • a x, by simp [e, c, dd, pow_add, mul_smul, smul_sub]⟩⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : P × ((Fin (r j) → R) →ₗ[R] Y.X (j - 1)) × ((Fin (r (j + 1)) → R) →ₗ[R] Fin (r j) → R) →ₗ[R] Module.End R (Fin (r j) → R),
      ∀ x, φ x = s ∘ₗ ((T x.1).f j).hom ∘ₗ e + (s ∘ₗ (Y.d (j - 1) j).hom) ∘ₗ x.2.1 + x.2.2 ∘ₗ w :=
    ⟨⟨⟨fun x => s ∘ₗ ((T x.1).f j).hom ∘ₗ e + (s ∘ₗ (Y.d (j - 1) j).hom) ∘ₗ x.2.1 + x.2.2 ∘ₗ w, fun _ _ => LinearMap.ext fun _ => by simp; abel⟩,
      fun _ _ => LinearMap.ext (by simp)⟩, fun _ => rfl⟩
  obtain ⟨Λ, hΛ⟩ := extend (isBaseChange_baseChangeHom R k _ _) φ (τ ∘ₗ .fst _ _ _) fun x (z : (φ x).baseChange k = 0) => by
    refine nil x.1 (φ x).charpoly _ n (by rw [← LinearMap.charpoly_baseChange, z, LinearMap.charpoly_zero]) fun v c => ?_
    obtain ⟨y, o⟩ := rel_aeval s (φ x) (u ^ n • T x.1 : Y ⟶ Y) (fun v c => by
      obtain ⟨a, y, b⟩ := cy v c
      exact ⟨x.2.1 (s v) - ((T x.1).f _).hom y, by simp [hφ, a, b, d_comm (T x.1)]; abel⟩) (φ x).charpoly v c
    generalize aeval (A := End Y) _ (φ x).charpoly = g at o ⊢
    obtain ⟨-, y', b⟩ := cy ((g.f j).hom v + (Y.d (j - 1) j).hom y) (by rw [map_add, dd, d_comm g, c]; simp)
    rw [← o, LinearMap.aeval_self_charpoly, LinearMap.zero_apply, map_zero, eq_comm, sub_eq_zero] at b
    exact ⟨y' - u ^ n • y, show _ = u ^ n • (g.f j).hom v by simp [← b]⟩
  have z₁ (α) : Λ ((s ∘ₗ (Y.d (j - 1) j).hom).baseChange k ∘ₗ α) = 0 := LinearMap.congr_fun ((isBaseChange_baseChangeHom R k _ (Fin (r j) → R)).algHom_ext
    (Λ ∘ₗ LinearMap.llcomp k _ _ _ ((s ∘ₗ (Y.d (j - 1) j).hom).baseChange k)) 0 fun α => by
      simpa [hφ, LinearMap.baseChange_comp, LinearMap.llcomp_apply'] using hΛ (0, α, 0)) α
  have z₂ (β) : Λ (β ∘ₗ w.baseChange k) = 0 := LinearMap.congr_fun ((isBaseChange_baseChangeHom R k (Fin (r j) → R) (Fin (r (j + 1)) → R)).algHom_ext
    (Λ ∘ₗ LinearMap.lcomp k _ (w.baseChange k)) 0 fun β => by simpa [hφ, LinearMap.baseChange_comp, LinearMap.lcomp_apply'] using hΛ (0, 0, β)) β
  refine ⟨Λ ∘ₗ LinearMap.llcomp k _ _ _ (s.baseChange k) ∘ₗ LinearMap.lcomp k _ (e.baseChange k), fun x => ?_, fun f kl => ?_⟩
  · simpa [hφ, LinearMap.baseChange_comp, LinearMap.llcomp_apply', LinearMap.lcomp_apply'] using hΛ (x, 0, 0)
  obtain ⟨γ, hγ⟩ := exists_inv (w.baseChange k)
  replace de (x) := congrArg (·.baseChange k x) de
  simp only [LinearMap.baseChange_comp, LinearMap.comp_apply] at de
  obtain ⟨α, hα⟩ := lifts (f ∘ₗ e.baseChange k ∘ₗ (.id - γ ∘ₗ w.baseChange k)) ((Y.d (j - 1) j).hom.baseChange k) fun x =>
    kl _ ((de _).trans ((congrArg _ (hγ x)).trans (map_zero _)))
  refine (congrArg Λ (LinearMap.ext fun x => ?_)).trans ((LinearMap.ker Λ).add_mem (z₁ α) (z₂ (s.baseChange k ∘ₗ f ∘ₗ e.baseChange k ∘ₗ γ)))
  simp [LinearMap.baseChange_comp, hα]

end ArtinAllFields.EF.RankInduction₂.Purity₃.ModuleAnnihilators
