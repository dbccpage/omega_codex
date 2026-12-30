import Gln.GaussianModel.AllRanks.Complexes.FibreClasses
import Gln.GaussianModel.AllRanks.Complexes.NullClasses
import Gln.GaussianModel.Ramanujan.Pairing.EulerTorsionSections
import Gln.GaussianModel.Ramanujan.LengthCategory.LargeCoefficients.Main
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
import Mathlib.Algebra.Category.ModuleCat.Free

noncomputable section
namespace Grand.GradedComplexes
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Real Toric Function
open RamanujanBound.Descent (cone tri_cone)
open scoped ModuleCat.Algebra ToricAlg.Sheaf

variable {r : ℕ} {R : Type} [Ring R] [BigLength R]

def charge [NeZero r] (s : Scale r) : Polynomial ℝ := ∑ n, .monomial n.1 (s.coef n).re

section
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {𝔸 : Axes 𝒜 r} {s : Scale r}

theorem hsum_eq_zero (b : s.b₀ = 0) {E : 𝔸.Large R} (h : ∀ n ≤ s.b₁.toNat, ∀ j ≠ 0, E.hl (n • 𝔸.h) j = 0) {J : Set ℤ} (z : 0 ∉ J := by simp) : E.hsum s J = 0 :=
  Finset.sum_eq_zero fun n m => ENNReal.tsum_eq_zero.2 fun j => by
    rw [Finset.mem_Icc] at m
    lift n to ℕ using by omega
    exact natCast_zsmul 𝔸.h n ▸ h n (by omega) j (ne_of_mem_of_not_mem j.2 z)

theorem sector_of_homologyLength_eq_zero [NeZero r] {σ : Stability (𝔸.Mod R)} (st : Standard s σ) (b : s.b₀ = 0) {E : 𝔸.Mod R}
    (h : ∀ n ≤ s.b₁.toNat, ∀ j ≠ 0, E.obj.hl (n • 𝔸.h) j = 0) : Pairing.Sector Empty.elim σ E :=
  have := s.le; have := two_le_pi
  ⟨nofun, (σ.mass_lo_eq_zero.1 (le_antisymm ((st.mass_lo_le E).trans (by rw [hsum_eq_zero b h]; simp)) (σ.mass_nonneg _))).mono,
    (σ.mass_hi_eq_zero.1 (le_antisymm ((st.mass_hi_le E).trans (by rw [hsum_eq_zero b h]; simp)) (σ.mass_nonneg _))).mono⟩

theorem exists_functor [NeZero r] [Algebra ℚ R] {σ : Stability (𝔸.Mod R)} (st : Standard s σ) (b : s.b₀ = 0) {β : 𝔸.Mod R → ℝ} (add : TriAdditive β) {c : ℝ}
    (pos : 0 ≤ c) (le : ∀ F, |β F| ≤ c * σ.mass F) {P : Type} [SmallCategory P] [Preadditive P] (M : P ⥤ GrMod 𝒜 (ModuleCat.{0} R)) [M.Additive]
    (fin : ∀ i, isFin _ ((𝔸.of R).obj (M.obj i))) (good : ∀ i (n : ℕ), 𝔸.Good (M.obj i) (n • 𝔸.h)) :
    ∃ (C : LenCat ℚ) (Φ : P ⥤ C) (_ : Φ.Additive), (∀ i, len (Φ.obj i) = 2 * c * (σ.Z ⟨_, fin i⟩).re + β ⟨_, fin i⟩) ∧
      (∀ {i j} (f : i ⟶ j), (∀ {Q} {u : _ ⟶ Q}, IsTri ((𝔸.of R).map (M.map f)) u → ∀ n ≤ s.b₁.toNat, ∀ j ≠ 0, Q.hl (n • 𝔸.h) j = 0) → Mono (Φ.map f)) ∧
      ∀ W : ShortComplex P, IsTri ((𝔸.of R).map (M.map W.f)) ((𝔸.of R).map (M.map W.g)) → (W.map Φ).ShortExact := by
  let F := inducedFunctor M.obj ⋙ 𝔸.of R
  let J := (isFin _).lift F fin
  have : (HomologicalComplex.single (GrMod 𝒜 (ModuleCat.{0} R)) (.up ℤ) 0).Linear ℚ := inferInstanceAs ((CochainComplex.singleFunctor _ 0).Linear ℚ)
  have : J.Linear ℚ := ⟨fun f c => ObjectProperty.hom_ext _ (F.map_smul c f)⟩
  have sec i : Pairing.Sector Empty.elim σ (J.obj i) := sector_of_homologyLength_eq_zero st b fun n _ j z => (cohomologyLength_of_good₂ (good i n) j).trans (ite_eq_right z)
  obtain ⟨C, Φ, _, -, len, mono, ex⟩ := Pairing.exists_phi pos ℚ J sec (β ·.obj) (fun _ _ _ ⟨_, _, _, e⟩ _ => add (Slicing.Heart.shortExact_iff.1 e).isExt) fun _ _ => le _
  let T : P ⥤ InducedCategory _ M.obj := ⟨id, fun f => ⟨M.map f⟩, fun _ => InducedCategory.hom_ext (M.map_id _), fun _ _ => InducedCategory.hom_ext (M.map_comp ..)⟩
  have : T.Additive := ⟨InducedCategory.hom_ext M.map_add⟩
  refine ⟨C, T ⋙ Φ, inferInstance, len, fun f h => mono (T.map f) _ (tri_cone _) (sector_of_homologyLength_eq_zero st b (h (FinPart.isTri_iff.1 (tri_cone (J.map (T.map f)))))), fun W w => ?_⟩
  have t : IsTri (J.map (T.map W.f)) (J.map (T.map W.g)) := FinPart.isTri_iff.2 w
  have z := isZero_zero (𝔸.Mod R)
  refine shortExact_of_mono (ex (W.map T) _ _ _ _ _ _ (Category.id_comp _) (Category.comp_id _) (.zero_id z _) t (.id_zero _ z) ⟨nofun, .zero z⟩ (sec _) (sec _)
    ⟨nofun, .zero z⟩) (mono _ _ t (sec _)) ((len _).trans (.trans ?_ (congrArg₂ (· + ·) (len _) (len _)).symm))
  simp only [σ.additive t.isExt, add t.isExt, Complex.add_re]; ring

theorem exists_length : ∃ (R : Type) (_ : Ring R) (_ : BigLength R) (V : ModuleCat.{0} R), 0 < (elen V).toReal := by
  let : SemiLength (FGModuleCat.{0} ℚ) := ⟨fun V => Module.finrank ℚ V, by simp, fun T h => by
    have : Module.Finite ℚ (T.map (forget₂ _ (ModuleCat ℚ))).X₁ := T.X₁.2
    have : Module.Finite ℚ (T.map (forget₂ _ (ModuleCat ℚ))).X₃ := T.X₃.2
    exact_mod_cast ModuleCat.free_shortExact_finrank_add (h.map_of_exact (forget₂ _ (ModuleCat ℚ))) rfl rfl⟩
  obtain ⟨C, ⟨F⟩⟩ := exists_lenCat ℚ (FGModuleCat.{0} ℚ)
  refine ⟨_, _, C.enlarge.big, C.enlarge.F.obj (F.obj (.of ℚ ℚ)), ?_⟩
  rw [C.enlarge.elen_obj, len_obj F.toFunctor, show len (FGModuleCat.of ℚ ℚ) = Module.finrank ℚ ℚ from rfl]; simp

theorem charge_pos [NeZero r] (b : s.b₀ = 0) : 0 < (charge s).eval 1 := by
  obtain ⟨R, _, _, V, pos⟩ := exists_length
  let N : GrMod (spaceDeg r) (ModuleCat.{0} R) := .mk' (fun _ => V) (fun _ _ x _ => MvPolynomial.eval 1 x • 𝟙 V) (by simp [add_smul]) (by simp) (by simp [mul_smul])
  have good : ∀ a, (space r).Good N a := good_of_inverts ((space r).form 0) ⟨1, Ideal.subset_span ⟨0, by simp⟩⟩ fun a c e => by
    rw [GrMod.mk'_act (eq_sub_of_add_eq e ▸ (space r).mem 0)]; simpa using IsIso.id V
  obtain ⟨E, hl, chi⟩ : ∃ E : (space r).Mod R, (∀ a, ∀ j ≠ 0, E.obj.hl a j = 0) ∧ ∀ a, E.obj.chi a = (elen V).toReal :=
    ⟨⟨_, fin_of_good (g := 0) fun _ => ⟨good _, (ENNReal.toReal_pos_iff.1 pos).2.ne⟩⟩, fun a j n => (cohomologyLength_of_good₂ (good a) j).trans (ite_eq_right n),
      fun a => chi_of_good (good a)⟩
  have := s.le; have := two_le_pi
  have k := (s.lines R).proj_pos (θ := 0) (E := (FinPart.map ((space r).U R)).obj E)
    ⟨(Slicing.upper_obj.1 (upper_U (s := s) (hsum_eq_zero b fun _ _ => hl _))).mono, below_U (s := s) (hsum_eq_zero b fun _ _ => hl _)⟩ fun z => pos.ne' <|
      (chi 0).symm.trans (congrFun (chi_of_isZero (esize_eq_zero.1 (le_zero_iff.1 ((le_esize_U E.obj).trans_eq (esize_eq_zero.2 (FinPart.isZero_iff.1 z)))))) 0)
  simpa [Stability.proj, Z_lines_U, chi, charge, Polynomial.eval_finsetSum, ← Finset.sum_mul, pos] using k

end

variable {E : Type} [AddCommGroup E] (𝒜 : ToricAlg E) (X : Fan E)

variable (R) in
abbrev sheafMod : 𝒜.Sheaf R ⥤ GrMod (graded 𝒜 X.G) (ModuleCat.{0} R) where
  obj S := S.mod X.G
  map {S T} f := filtMap f.1 f.2.1 fun a => show full S.sec a.1 ≤ (full T.sec a.1).comap f.1 from
    iSup_le fun P x m => le_full (N := T.sec) P.2.1 P.2.2 (f.2.2 P.2.1 x m)
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (sheafMod R 𝒜 X).Additive := ⟨rfl⟩

variable {𝒜}

theorem isTri_sheaf {S T V : 𝒜.Sheaf R} {f : S ⟶ T} {g : T ⟶ V} (h : ToricAlg.Sheaf.Short f g) :
    IsTri (((axes 𝒜 X).of R).map ((sheafMod R 𝒜 X).map f)) (((axes 𝒜 X).of R).map ((sheafMod R 𝒜 X).map g)) := by
  have key (W : ShortComplex (GrMod (graded 𝒜 X.G) (ModuleCat.{0} R))) (h : ∀ a : X.G, IsPolytope a.1 → (W.map (GrMod.eval _ _ a)).ShortExact) : (axes 𝒜 X).Short W := by
    have z {M : GrMod (graded 𝒜 X.G) (ModuleCat.{0} R)} (h : ∀ a : X.G, IsPolytope a.1 → IsZero (M.obj a)) : (axes 𝒜 X).negligible R M :=
      negligible_of_torsion fun i a m => (X.eventually_polytope a).exists.imp fun n p => smul_of_eq_zero.1 <| by
        rw [Pairing.Tot.smul_of _ (((axes 𝒜 X).form i).pow_mem n rfl) (add_comm ..), Pairing.Tot.of_eq_zero]
        exact (ModuleCat.subsingleton_of_isZero (h _ p)).elim ..
    exact ⟨z fun a p => (@isZero_kernel_of_mono _ _ _ _ _ _ (h a p).mono_f _).of_iso (PreservesKernel.iso (GrMod.eval _ _ a) W.f),
      z fun a p => ((ShortComplex.exact_iff_isZero_homology _).1 (h a p).exact).of_iso (W.mapHomologyIso (GrMod.eval _ _ a)).symm,
      z fun a p => (@isZero_cokernel_of_epi _ _ _ _ _ _ (h a p).epi_g _).of_iso (PreservesCokernel.iso (GrMod.eval _ _ a) W.g)⟩
  refine (axes 𝒜 X).isTri_of_short <| key ((ShortComplex.mk f g h.zero).map (sheafMod R 𝒜 X)) fun a p => .mk' ((ShortComplex.moduleCat_exact_iff _).2 fun y z => ?_)
    ((ModuleCat.mono_iff_injective _).2 ((injective_iff_map_eq_zero _).2 fun x z => ?_)) ((ModuleCat.epi_iff_surjective _).2 fun y => ?_)
  · obtain ⟨x, m, e⟩ := h.mid p y.1 ((T.full_sec p).le y.2) (congrArg Subtype.val z)
    exact ⟨⟨x, (S.full_sec p).ge m⟩, Subtype.ext e⟩
  · exact Subtype.ext (h.inj p x.1 ((S.full_sec p).le x.2) (congrArg Subtype.val z))
  · obtain ⟨x, m, e⟩ := h.onto p y.1 ((V.full_sec p).le y.2)
    exact ⟨⟨x, (T.full_sec p).ge m⟩, Subtype.ext e⟩

theorem hl_cone_eq_zero_of_injective {S T : 𝒜.Sheaf R} {f : S ⟶ T} {C} {u : _ ⟶ C} (t : IsTri (((axes 𝒜 X).of R).map ((sheafMod R 𝒜 X).map f)) u) {b : ℕ}
    (inj : ∀ x ∈ S.sec (b • X.h.1), f.1 x = 0 → x = 0) (n) (l : n ≤ b) (j) (z : j ≠ 0) : C.hl (n • X.h) j = 0 := by
  have p : IsPolytope (n • X.h).1 := X.polytope.nsmul n
  have key {M N : GrMod (graded 𝒜 X.G) (ModuleCat.{0} R)} {f : M ⟶ N} {u : _ ⟶ C} (t : IsTri (((axes 𝒜 X).of R).map f) u) {a} (m : (axes 𝒜 X).Good M a)
      (n : (axes 𝒜 X).Good N a) (_ : Mono (f.app a)) (fin : elen (M.obj a) ≠ ⊤) : C.hl a j = 0 := by
    obtain ⟨x, y, e, v, w⟩ := exists_homologyLength_eq_add t a j
    rw [cohomologyLength_of_good₂ n, ite_eq_right z, eq_comm, add_eq_zero] at v
    rw [cohomologyLength_of_good₂ m] at w
    have := (good_iff.1 m).1; have := (good_iff.1 n).1
    rw [e, v.2, zero_add]
    split_ifs at w with k
    · rw [k, hrank_of_map_eq_imageLength, imageLength_of_mono] at w; exact (ENNReal.add_left_inj fin).1 (by rw [← w, zero_add])
    · exact (add_eq_zero.1 w.symm).1
  refine key t (S.good X _ p) (T.good X _ p) ((ModuleCat.mono_iff_injective _).2 ((injective_iff_map_eq_zero _).2 fun x z => Subtype.ext ?_))
    (by have := S.finite p; rwa [← S.full_sec p] at this)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' l
  have q : IsPolytope ((k + n) • X.h.1) := X.polytope.nsmul _
  refine (𝒜.unit.val_isUnit (k • X.x 0)).smul_eq_zero.1 (inj _ ((S.full_sec q).le ?_) ((f.2.1 ..).trans ((congrArg _ (congrArg Subtype.val z)).trans (map_zero _))))
  exact add_smul k n X.h.1 ▸ 𝒜.smul_mem_full S.act_mem (𝒜.unit_mem_full (map_nsmul lin k (X.x 0) ▸ nsmul_le_nsmul_right (X.le 0) k)) x.2

theorem chernChar_nsmul {D : Val E → ℝ} (t : IsToric D) (n : ℕ) : Chow.ch (n • D) = Chow.ch D ^ n := by
  simpa only [Finset.sum_const, Finset.prod_const, Finset.card_range] using Chow.chernCharacter_sum (s := .range n) fun _ => t

theorem realised [FineAxes (axes 𝒜 X)] {s : Scale (X.r + 1)} (b : s.b₀ = 0) {p : MvPolynomial X.G ℝ} {c : ℝ} (pos : 0 ≤ c)
    (h : ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], ∃ σ : Stability ((axes 𝒜 X).Mod R), Standard s σ ∧ ∀ F, |(p • hilbert F) 0| ≤ c * σ.mass F) :
    Lift.Realised 𝒜 (((2 * c) • charge s).aeval (Chow.ch X.h.1) + X.cls p) (s.b₁.toNat • X.h.1) := fun R _ _ _ I S => by
  obtain ⟨σ, st, le⟩ := h R
  obtain ⟨C, Φ, _, len, mono, ex⟩ := exists_functor st b (fun _ _ _ t => by simp [hilbert_additive t]) pos le (inducedFunctor S ⋙ sheafMod R 𝒜 X)
    (fun i => ((S i).complex X).property) fun i n => (S i).good X (n • X.h) (X.polytope.nsmul n)
  refine ⟨C, Φ, ‹_›, fun i => (len i).trans ?_, fun f inj => mono f fun t => hl_cone_eq_zero_of_injective X t inj, fun W w => ex W (isTri_sheaf X w)⟩
  suffices ∀ F, hilbert F = X.hilbert (S i).chi → 2 * c * (σ.Z F).re + (p • hilbert F) 0 = (S i).chi (((2 * c) • charge s).aeval (Chow.ch X.h.1) + X.cls p) from
    this _ ((S i).hilbert_complex X)
  intro F e
  simp only [st.Z_eq, ← coe_hilbert, e, X.smul_hilbert, X.hilbert_apply, AddSubgroup.coe_nsmul, chernChar_nsmul (X.toric X.h)]
  simp [charge, ← Algebra.smul_def]

end Grand.GradedComplexes
