import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizedStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.ArthurClozel.StrongLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.HeckeCharacter
open NumberField Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL.La
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
variable {n l : ℕ} [Fact l.Prime] {F k : Fld} {c : G}
theorem complexConjugation_sq (h : IsCx c) : c * c = 1 := by
  obtain ⟨φ, h⟩ := h
  exact AlgEquiv.ext fun x => φ.injective (by simp [h])
theorem exists_complexConjugation₂ : ∃ c, IsCx c :=
  let φ : Qb →+* ℂ := (IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ)
  (exists_conj φ).imp fun _ h => ⟨φ, h⟩
theorem not_both (fd : FiniteDimensional ℚ k) (h : IsTotallyReal k) (h' : IsCMField k) : False := by
  have := nf k
  obtain ⟨w⟩ : Nonempty (InfinitePlace k) := inferInstance
  exact InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w) (IsTotallyReal.isReal w)
theorem ext_emb (ψ : k →+* ℂ) : ∃ φ : Qb →+* ℂ, ∀ a : k, φ a = ψ a := by
  let := ψ.toAlgebra
  exact ⟨(IsAlgClosed.lift : Qb →ₐ[k] ℂ), fun a => (IsAlgClosed.lift : Qb →ₐ[k] ℂ).commutes a⟩
theorem real_of (t : IsTotallyReal k) {a} (ha : a ∈ k) (φ : Qb →+* ℂ) : (starRingEnd ℂ) (φ a) = φ a :=
  RingHom.congr_fun (IsTotallyReal.complexEmbedding_isReal (φ.comp (algebraMap k Qb))) ⟨a, ha⟩
theorem cc_eq [FiniteDimensional ℚ k] [IsCMField k] (h : IsCx c) (a : k) :
    (IsCMField.complexConj k a : Qb) = c a := by
  obtain ⟨φ, h⟩ := h
  exact φ.injective (by
    rw [h]; exact IsCMField.complexEmbedding_complexConj _ (φ.comp (algebraMap _ Qb)) a)
theorem plus_self (fd : FiniteDimensional ℚ k) (t : IsTotallyReal k) : Plus k k :=
  ⟨fd, .inl t, fun _ => ⟨fun h => ⟨h, real_of t h⟩, And.left⟩⟩
theorem ex_plus (fd : FiniteDimensional ℚ k) (t : IsTotallyReal k ∨ IsCMField k) : ∃ F, Plus F k :=
  ⟨{ carrier := {a | a ∈ k ∧ ∀ φ : Qb →+* ℂ, (starRingEnd ℂ) (φ a) = φ a}
     mul_mem' := fun a b => ⟨mul_mem a.1 b.1, fun φ => by simp [a.2, b.2]⟩
     add_mem' := fun a b => ⟨add_mem a.1 b.1, fun φ => by simp [a.2, b.2]⟩
     algebraMap_mem' := fun a => ⟨k.algebraMap_mem a, fun φ => by simp⟩
     inv_mem' := fun _ a => ⟨inv_mem a.1, fun φ => by simp [a.2]⟩ }, fd, t, fun _ => Iff.rfl⟩
namespace P
variable (h : Plus F k)
include h
theorem le : F ≤ k := fun a ha => ((h.2.2 a).1 ha).1
theorem fd : FiniteDimensional ℚ F :=
  have := h.1; .of_injective (IntermediateField.inclusion (le h)).toLinearMap (RingHom.injective _)
theorem cx (hc : IsCx c) : c ∈ Gal F := mem_Gal.2 fun x hx => by
  obtain ⟨φ, e⟩ := hc
  exact φ.injective (by rw [e, ((h.2.2 x).1 hx).2])
theorem eq (t : IsTotallyReal k) : F = k :=
  le_antisymm (le h) fun a ha => (h.2.2 a).2 ⟨ha, real_of t ha⟩
theorem mem (cm : IsCMField k) (hc : IsCx c) {a} (ha : a ∈ k) (e : c a = a) : a ∈ F := by
  have := h.1
  refine (h.2.2 a).2 ⟨ha, fun φ => ?_⟩
  have := IsCMField.complexEmbedding_complexConj k (φ.comp (algebraMap k Qb)) ⟨a, ha⟩
  exact this.symm.trans (congrArg φ ((cc_eq hc ⟨a, ha⟩).trans e))
theorem cmem (cm : IsCMField k) (hc : IsCx c) {a} (ha : a ∈ k) : c a ∈ k := by
  have := h.1
  exact cc_eq hc ⟨a, ha⟩ ▸ (IsCMField.complexConj k ⟨a, ha⟩).2
theorem complexConj_not_mem_gal_of_isCMField (cm : IsCMField k) (hc : IsCx c) : c ∉ Gal k := fun m => by
  have := h.1
  exact IsCMField.complexConj_ne_one k (AlgEquiv.ext fun a => Subtype.ext
    ((cc_eq hc a).trans (mem_Gal.1 m a a.2)))
theorem two (hc : IsCx c) {s} (hs : s ∈ Gal F) (hn : s ∉ Gal k) : s * c ∈ Gal k := by
  rcases h.2.1 with t | cm
  · exact (hn (eq h t ▸ hs)).elim
  have cc : ∀ a, c (c a) = a := fun a => congr($(complexConjugation_sq hc) a)
  have key : ∀ d ∈ k, c d = -d → s d = d ∨ s d = -d := fun d hd e =>
    sq_eq_sq_iff_eq_or_eq_neg.1 (by
      rw [← map_pow]; exact mem_Gal.1 hs _ (mem h cm hc (pow_mem hd 2) (by simp [e])))
  have pl : ∀ a ∈ k, s (a + c a) = a + c a := fun a ha =>
    mem_Gal.1 hs _ (mem h cm hc (add_mem ha (cmem h cm hc ha)) (by simp [cc, add_comm]))
  have mi : ∀ a ∈ k, a - c a ∈ k ∧ c (a - c a) = -(a - c a) := fun a ha =>
    ⟨sub_mem ha (cmem h cm hc ha), by simp [cc]⟩
  obtain ⟨b, hb, nb⟩ : ∃ b ∈ k, s b ≠ b := by simpa [mem_Gal] using hn
  have b1 : s (b - c b) ≠ b - c b := fun e => nb (by
    have := pl b hb
    rw [map_sub] at e; rw [map_add] at this
    linear_combination (e + this) / 2)
  have b2 := (key _ (mi b hb).1 (mi b hb).2).resolve_left b1
  have b0 : b - c b ≠ 0 := fun e => b1 (by simp [e])
  refine mem_Gal.2 fun a ha => ?_
  have := mem_Gal.1 hs _ (mem h cm hc (mul_mem (mi a ha).1 (mi b hb).1)
    (by rw [map_mul, (mi a ha).2, (mi b hb).2, neg_mul_neg]))
  rw [map_mul, b2, mul_neg, ← neg_mul, mul_left_inj' b0, map_sub] at this
  have p := pl a ha
  rw [map_add] at p
  show s (c a) = a
  linear_combination (this + p) / 2
theorem idx {s t} (hs : s ∈ Gal F) (ht : t ∈ Gal F) (a : s ∉ Gal k) (b : t ∉ Gal k) : s * t ∈ Gal k := by
  obtain ⟨c, hc⟩ := exists_complexConjugation₂
  have := mul_mem (two h hc hs a) (inv_mem (two h hc (inv_mem ht) (mt inv_mem_iff.1 b)))
  simpa [mul_assoc] using this
theorem nml {s g} (hs : s ∈ Gal F) (hg : g ∈ Gal k) : s * g * s⁻¹ ∈ Gal k := by
  by_cases a : s ∈ Gal k
  · exact mul_mem (mul_mem a hg) (inv_mem a)
  · exact idx h (mul_mem hs (gal_anti (le h) hg)) (inv_mem hs) (fun m => a ((mul_mem_cancel_right hg).1 m))
      (mt inv_mem_iff.1 a)
theorem conj_mul_conj_mem_gal (hc : IsCx c) {g} (hg : g ∈ Gal k) : c * g * c ∈ Gal k := by
  simpa [inv_eq_of_mul_eq_one_right (complexConjugation_sq hc)] using nml h (cx h hc) hg
end P
theorem plus_sup {E₀ : Fld} (hF : TR F) (hE : ImaginaryQuadratic E₀) : Plus F (F ⊔ E₀) ∧ IsCMField ↥(F ⊔ E₀) := by
  obtain ⟨fd, _, cm, -, -, -, -, c5⟩ := GaloisRepresentationBasics.cmf F E₀ hF hE
  refine ⟨⟨fd, .inr cm, fun a => ⟨fun h => ⟨le_sup_left (a := F) h, real_of hF.2 h⟩, fun h => ?_⟩⟩, cm⟩
  refine mem_of_fixed fun g hg => ?_
  by_cases e : g ∈ Gal E₀
  · exact mem_Gal.1 (mem_Gal_sup.2 ⟨hg, e⟩) a h.1
  · obtain ⟨c, φ, hc⟩ := exists_complexConjugation₂
    rw [← c5 g hg e ⟨a, h.1⟩, cc_eq ⟨φ, hc⟩]
    exact φ.injective (by rw [hc, h.2])
def dl (A : Type) [Ring A] (k : Fld) (g : G) : A := if g ∈ Gal k then 1 else -1
theorem quadraticCharacter_of_mem {A : Type} [Ring A] {g} (h : g ∈ Gal k) : dl A k g = 1 := if_pos h
theorem dl_eq_neg_one_of_not_mem_gal {A : Type} [Ring A] {g} (h : g ∉ Gal k) : dl A k g = -1 := if_neg h
theorem isHom_quadraticCharacter (A : Type) [Ring A] (h : Plus F k) : IsHom (Gal F) (dl A k) := fun a ha b hb => by
  by_cases x : a ∈ Gal k <;> by_cases y : b ∈ Gal k
  · simp [dl, x, y, mul_mem]
  · simp [dl, x, y, mul_mem_cancel_left x]
  · simp [dl, x, y, mul_mem_cancel_right y]
  · simp [dl, x, y, P.idx h ha hb x y]
theorem continuous_quadraticCharacter (A : Type) [Ring A] [TopologicalSpace A] (fd : FiniteDimensional ℚ k) : Continuous (dl A k) :=
  Continuous.if (by
    have : IsClopen (Gal k : Set G) := ⟨Subgroup.isClosed_of_isOpen _ (isOpen_Gal k), isOpen_Gal k⟩
    intro a ha
    exact (Set.notMem_empty a (this.frontier_eq ▸ ha)).elim) continuous_const continuous_const
theorem dl_mul_self_eq_one {A : Type} [Ring A] (g) : dl A k g * dl A k g = 1 := by unfold dl; split_ifs <;> simp
def nu (l : ℕ) [Fact l.Prime] (k : Fld) (e : ℤ) (j : ℕ) (g : G) : Ql l := eps l g ^ e * dl _ k g ^ j
theorem nu_mem {e j g} (h : g ∈ Gal k) : nu l k e j g = eps l g ^ e := by simp [nu, quadraticCharacter_of_mem h]
theorem nu_chr (h : Plus F k) (e j) : IsChr (Gal F) (nu l k e j) :=
  ⟨fun a ha b hb => by simp only [nu, isHom_quadraticCharacter _ h a ha b hb, GaloisComparison.eps_mul, mul_zpow, mul_pow]; ring,
    by simp [nu, dl, GaloisComparison.eps_one],
    (((GaloisComparison.eps_cont l).zpow₀ e fun g => .inl (eps_ne g)).mul ((continuous_quadraticCharacter _ h.1).pow j)).continuousOn⟩
theorem nu_add (a e j g) : eps l g ^ a * nu l k e j g = nu l k (a + e) j g := by
  rw [nu, nu, zpow_add₀ (eps_ne g), mul_assoc]
theorem eps_W (x : Pt) (hl : (l : Zb) ∉ x.P) {g} (hg : g ∈ x.W) : eps l g = (x.q : Ql l) ^ deg x.k x.P g := by
  have := x.fd; have := x.max
  have hφ := frob_Phi x.k x.P
  have h1 := LocalLiftingRing.B.cyclotomicChar_eq_one_of_mem_inertia x.max hl (mem_inertia_of_mem_localInertiaGroup (frob_dec hφ hg))
  let E : G →* (Ql l)ˣ := MonoidHom.toHomUnits ⟨⟨eps l, GaloisComparison.eps_one l⟩, GaloisComparison.eps_mul l⟩
  have h2 : E _ = 1 := Units.ext h1
  rw [map_mul, map_inv, inv_mul_eq_one, map_zpow] at h2
  rw [← LocalLiftingRing.B.eps_frob x.max hl hφ]
  exact (congrArg Units.val h2).symm.trans (Units.val_zpow_eq_zpow_val _ _)
theorem abs_W (R : WeilDeligneTheory.T.Rec) (x : Pt) (w : x.W) : abI (localIdeleEmbedding₂ x.v (weilReciprocityMap x w)) = (x.q : ℝ) ^ deg x.k x.P w := by
  rw [ideleNorm_localIdeleInclusion, SymplecticTransfer.norm_of_val x.v (R.val x w), (weil.phi x).2.2.2]; rfl
theorem abs_loc (R : WeilDeligneTheory.T.Rec) (x : Pt) (w : x.W) (e : ℤ) :
    ((Hecke.abs x.k e).loc x.v (weilReciprocityMap x w) : ℂ) = (x.q : ℂ) ^ (deg x.k x.P w * e) := by
  rw [Hecke.loc_apply]
  show (abI _ : ℂ) ^ (e : ℂ) = _
  rw [abs_W R, Complex.cpow_intCast, _root_.zpow_mul]; simp
theorem ex_chi (W : WeilGroupTheorems) (gr : GlobRec) [NumberField F] [NumberField k] (h : Plus F k) (e : ℤ) (j : ℕ) :
    ∃ χ : Hecke F, (∀ (l : ℕ) [Fact l.Prime] ι, IsGaloisCharacterOfHecke ι χ (nu l k e j)) ∧ IsNormPullback χ (Hecke.abs k e) ∧
      (∀ v c, IsConjAt F v.1 c → c ∈ Gal F → (χ.re v (-1) : ℂ) = dl ℂ k c ^ j) ∧
      ∀ x, ‖(χ.χ x : ℂ)‖ = abI x ^ e := by
  let d : Gal F →* ℂˣ := MonoidHom.toHomUnits ⟨⟨fun g => dl ℂ k g ^ j, by simp [dl]⟩, fun a b => by
    simp only [Subgroup.coe_mul, isHom_quadraticCharacter ℂ h a a.2 b b.2, mul_pow]⟩
  have c0 : Continuous fun g : Gal F => dl ℂ k g ^ j := ((continuous_quadraticCharacter ℂ h.1).comp continuous_subtype_val).pow j
  have cd : Continuous d := Units.continuous_iff.2 ⟨c0, c0.comp continuous_inv⟩
  obtain ⟨s1, s2, s3, s4⟩ := W.hecke.spec F ℂˣ d cd
  let χ : Hecke F := ⟨hecke F d * (Hecke.abs F e).χ, s1.mul (Hecke.abs F e).cont, fun a => by
    show hecke F d (WeilDeligneTheory.principalIdele₄ F a) * _ = 1
    rw [s2, (Hecke.abs F e).triv, mul_one]⟩
  have lc : ∀ P hP (w : (ptk F P hP).W), (χ.loc _ (weilReciprocityMap (ptk F P hP) w) : ℂ) =
      dl ℂ k w ^ j * ((ptk F P hP).q : ℂ) ^ (deg F P w * e) := fun P hP w => by
    have := abs_loc W.rc (ptk F P hP) w e
    rw [Hecke.loc_apply] at this
    refine (congrArg Units.val (χ.loc_apply (ptk F P hP).v _)).trans ?_
    have h4 := s4 (ptk F P hP).v P hP (ptk F P hP).ov w ⟨w, ((weil.le (ptk F P hP)).2 w.2).2⟩ (localIdeleEmbedding₂ _ _) rfl
      ⟨rfl, ev_update_self _ 1 _, fun w hw => ev_update_ne hw 1 _⟩
    exact congrArg₂ (· * ·) (congrArg Units.val h4) this
  refine ⟨χ, fun l _ ι => ⟨nu_chr h e j, fun P hP hl w => ?_⟩, fun P hP a b hab => Units.ext ?_,
    fun v c hc m => ?_, fun x => ?_⟩
  · rw [lc, nu, eps_W (ptk F P hP) hl w.2, mul_comm, ← _root_.zpow_mul]
    unfold dl; split_ifs <;> simp <;> rfl
  · obtain ⟨w', rfl⟩ := W.rc.surj _ b
    have le : (ptk F P hP).IsLocalExtension (ptk k P hP) := ⟨La.P.le h, rfl⟩
    obtain ⟨e1, f, -, e2, e3, -⟩ := weil.sub _ _ le
    have m := e1.le w'.2
    obtain rfl : a = weilReciprocityMap (ptk F P hP) ⟨w', m.1⟩ := Units.ext (hab.trans (W.rc.norm _ _ le _ w' rfl).symm)
    rw [lc, quadraticCharacter_of_mem (k := k) m.2, one_pow, one_mul]
    refine (abs_loc W.rc (ptk k P hP) w' e).trans ?_
    rw [e2, show deg F P w' = _ from e3 _ w'.2, Nat.cast_pow, ← zpow_natCast, ← _root_.zpow_mul, mul_assoc]
  · have := ((hecke_inf gr F cd).1 v (-1)).2 (by simp) ⟨c, m⟩ hc
    have a1 : abI (K := F) ((Pi.mulSingle v (-1), 1), 1) = 1 := by
      simp only [abI, Pi.mulSingle_apply, apply_ite]; simp
    show (hecke F d ((Pi.mulSingle v (-1), 1), 1) : ℂ) * (abI (K := F) ((Pi.mulSingle v (-1), 1), 1) : ℂ) ^ (e : ℂ) = _
    rw [this, a1]; simp [d]
  · obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (globalArtinMap₂ F x)
    show ‖(hecke F d x : ℂ) * (abI x : ℂ) ^ (e : ℂ)‖ = _
    rw [s3 x g hg.symm, norm_mul, Complex.cpow_intCast, norm_zpow, Complex.norm_real, Real.norm_of_nonneg (ideleNorm_pos₂ x).le]
    have : ‖dl ℂ k g‖ = 1 := by unfold dl; split_ifs <;> simp
    simp [d, this]
end AutomorphicRepresentationsGL.La
