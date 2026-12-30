import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ConstituentModules
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.PolynomialKernels
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Families.CohomologyLines
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.EigenvectorBaseChange
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas.ArcCohomologyAlgebra
open CategoryTheory IsLocalRing Function
open Ex (OrdinaryComplexParts)
open ArtinAllFields.OperatorCalculus (tens)
open FreeMonoid (lift)
open Finsupp renaming linearCombination → lc
attribute [-simp] CategoryTheory.End.mul_def CategoryTheory.End.one_def
variable {O R k L K B V : Type} {Ω : Type*} [Monoid Ω] [CommRing O] [CommRing R] [CommRing k] [Ring B] [Algebra k B] [AddCommGroup V] [Module k V] {j : ℤ} {𝔐 : Submonoid Ω}

theorem lift_map (ρ : K → Ω) (ι : L → K) (w : FreeMonoid L) : lift ρ (w.map ι) = lift (ρ ∘ ι) w := by simp [FreeMonoid.lift_apply, FreeMonoid.toList_map]
theorem lift_mem {t : L → Ω} (h : ∀ l, t l ∈ 𝔐) (w) : lift t w ∈ 𝔐 := FreeMonoid.inductionOn w 𝔐.one_mem h fun _ _ a b => by rw [map_mul]; exact 𝔐.mul_mem a b

theorem lift_char {t : L → Ω} (h : ∀ l, t l ∈ 𝔐) (θ : Ω → k) (one : θ 1 = 1) (mul : ∀ x ∈ 𝔐, ∀ y ∈ 𝔐, θ (x * y) = θ x * θ y) (w) : θ (lift t w) = lift (fun l => θ (t l)) w :=
  FreeMonoid.inductionOn w one (fun _ => rfl) fun _ _ a b => by rw [map_mul, map_mul, mul _ (lift_mem h _) _ (lift_mem h _), a, b]

theorem ev_sum (g : R →+* k) (ρ : L → B) (a) : ev g ρ a = ∑ w ∈ a.coeff.support, g (a.coeff w) • lift ρ w := by simp only [Algebra.smul_def]; rfl

theorem ev_ev (g : R →+* k) (ρ : K → B) (f : O →+* R) (σ : L → Pol R K) (a) : ev g ρ (ev f σ a) = ev (g.comp f) (fun l => ev g ρ (σ l)) a := by
  induction a using TowerConstituents.ind <;> simp only [TowerConstituents.ev_C, TowerConstituents.ev_X, map_add, map_mul, RingHom.comp_apply, *]

theorem ev_subst (g : R →+* k) (ρ : L → B) (d a) : ev g (subst d g ρ) a = ev g ρ (ev (.id R) (subst d (.id R) (TowerConstituents.X R)) a) := by
  rw [ev_ev]; congr 2; ext; simp [subst, Finsupp.sum, ModuleAnnihilators.ev_smul]

theorem ev_comp (g : R →+* k) (ρ : L → B) (f : O →+* R) (a) : ev (g.comp f) ρ a = ev g ρ (ev f (TowerConstituents.X R) a) := by simp [ev_ev]

def Coef (g : R →+* k) (ρ : L → Module.End k V) (val : Ω → R) (t : L → Ω) : Prop := ∃ (v : V) (ℓ : V →ₗ[k] k), ∀ w, g (val (lift t w)) = ℓ (lift ρ w v)

section
variable {g : R →+* k} {ρ : L → Module.End k V} {val : Ω → R} {t : L → Ω} (h : Coef g ρ val t)
include h

theorem Coef.sub {V' : Type} [AddCommGroup V'] [Module k V'] {ρ' : L → Module.End k V'}
    (s : ∃ (N : Submodule k V') (π : V' →ₗ[k] V), N.map π = ⊤ ∧ ∀ l, ∀ x ∈ N, ρ' l x ∈ N ∧ π (ρ' l x) = ρ l (π x)) : Coef g ρ' val t := by
  obtain ⟨⟨v, ℓ, h⟩, N, π, su, e⟩ := And.intro h s
  obtain ⟨v, m, rfl⟩ : v ∈ N.map π := su.ge trivial
  have k (w) : lift ρ' w v ∈ N ∧ π (lift ρ' w v) = lift ρ w (π v) := FreeMonoid.inductionOn' w ⟨m, rfl⟩ fun l _ i => by simpa [i.2] using e l _ i.1
  exact ⟨v, ℓ ∘ₗ π, fun w => by simp [h, k]⟩

theorem Coef.ker (inj : Injective g) (s : R →+* O) (ι : K → L) {θ : K → O} (e : ∀ w, s (val (lift (t ∘ ι) w)) = lift θ w) (d) :
    kerOf g (subst d g (ρ ∘ ι)) ≤ kerOf s (subst d s θ) := fun a => by
  rw [RingHom.mem_ker, RingHom.mem_ker, ev_subst g, ev_subst s]
  generalize ev (.id R) (subst d (.id R) (TowerConstituents.X R)) a = a
  obtain ⟨v, ℓ, h⟩ := h
  intro z
  have : ∑ w ∈ a.coeff.support, a.coeff w * val (lift (t ∘ ι) w) = 0 := inj (by simpa [ev_sum, ← lift_map, h] using congrArg (fun f => ℓ (f v)) z)
  simpa [ev_sum, e] using congrArg s this
end

def form (q : O →+* R) (val : Ω → R) (t : L → Ω) : Pol O L →+ R := MonoidAlgebra.liftNC q.toAddMonoidHom fun w => val (lift t w)

theorem form_single (q : O →+* R) (val : Ω → R) (t : L → Ω) (w r) : form q val t (.single w r) = q r * val (lift t w) := MonoidAlgebra.liftNC_single ..
theorem form_sum (q : O →+* R) (val : Ω → R) (t : L → Ω) (a) : form q val t a = ∑ w ∈ a.coeff.support, q (a.coeff w) * val (lift t w) := rfl

theorem exists_md' [IsNoetherianRing O] [IsDomain R] [CharZero R] {Φ : Pol O L →+ R} (one : Φ 1 = 1) {e} (mul : ∀ x y, Φ (x * e * y) = Φ x * Φ y) {X : OrdinaryComplexParts O Ω} (fin : X.IsFin)
    (op : L → End X.X) (kill : ∀ a, (∀ j, Sh.OperatorProjectors.hAlg j _ (ev (.id O) op a) = 0) → Φ a = 0) :
    ∃ M : GeometricPointModule O L, M.Simple ∧ (∀ a, a ∈ M.ker ↔ ∀ x y, Φ (x * a * y) = 0) ∧ Sub ((tens M.g).cx.obj X.X) (fun l => (tens M.g).cx.map (op l)) M.ρ := by
  obtain ⟨P, hP⟩ : ∃ P : Ideal (Pol O L), ∀ a, a ∈ P ↔ ∀ x y, Φ (x * a * y) = 0 :=
    ⟨⟨⟨⟨{a | ∀ x y, Φ (x * a * y) = 0}, fun a b x y => by simp [mul_add, add_mul, a x y, b x y]⟩, fun _ _ => by simp⟩, fun c a h x y => by simpa [mul_assoc] using h (x * c) y⟩, fun _ => .rfl⟩
  have : P.IsTwoSided := ⟨fun c h => (hP _).2 fun x y => by simpa [mul_assoc] using (hP _).1 h x (c * y)⟩
  replace kill (a) (h : ∀ j, Sh.OperatorProjectors.hAlg j _ (ev (.id O) op a) = 0) : a ∈ P := (hP _).2 fun x y => kill _ (by simp [h])
  obtain ⟨u, hu, r, pf⟩ := fin.perf
  have rk (i) : ArtinAllFields.OperatorCalculus.RankAt (.id O) (𝟙 X.X) i (r i) := (pf i).elim fun k h => h.of_smul (hu.pow k)
  have : Module.Finite O (Pol O L ⧸ P) := by
    have no (i) := PurityFamilies.noeth_of (rk i)
    let Λ := LinearMap.pi fun i : r.support => ((Sh.OperatorProjectors.hAlg i _).comp (ModuleAnnihilators.evA O op)).toLinearMap
    have := Module.Finite.equiv Λ.quotKerEquivRange.symm
    refine .of_surjective (Λ.ker.liftQ (Ideal.Quotient.mkₐ O P).toLinearMap fun a z => Ideal.Quotient.eq_zero_iff_mem.2 (kill a fun i => ?_)) (Quot.ind fun x => ⟨Quot.mk _ x, rfl⟩)
    by_cases m : r i = 0; swap; exact congrFun z ⟨i, Finsupp.mem_support_iff.2 m⟩
    obtain ⟨s, h⟩ := PurityFamilies.rank_ker (m ▸ rk i)
    have z : ∀ x : X.X.homology i, x = 0 := ((ModuleCat.epi_iff_surjective (X.X.homologyπ i)).1 inferInstance).forall.2 fun c => by simpa using h c (Subsingleton.elim ..)
    exact LinearMap.ext fun _ => z _
  obtain ⟨M, s, rfl⟩ := exists_simple_module_ker_eq P (fun a b h => by
    simp only [hP] at h ⊢
    by_contra! n
    obtain ⟨⟨x, y, n⟩, x', y', n'⟩ := n
    exact mul_ne_zero n n' (by rw [← mul]; simpa only [mul_assoc] using h (y * e * x') x y')) fun n h => by
    have := (hP _).1 h 1 1
    rw [one_mul, ← nsmul_eq_mul, map_nsmul, one] at this
    simpa using this
  exact ⟨M, s, hP, (sub_iff ⟨r, pf⟩ fin.bd op s (hu.map _).ne_zero).2 fun a h => kill a fun j => (h j).elim fun n h => congrArg ModuleCat.Hom.hom ((hu.pow n).smul_eq_zero.1 h)⟩

theorem exists_simple [IsNoetherianRing O] [IsDomain R] [CharZero R] {q : O →+* R} (su : Surjective q) {val : Ω → O} {t : L ⊕ K → Ω} (mem : ∀ l, t l ∈ 𝔐) (one : q (val 1) = 1)
    (mul : ∃ e, ∀ x y, form q (q ∘ val) t (x * e * y) = form q (q ∘ val) t x * form q (q ∘ val) t y) (g : K → R)
    (eig : ∀ h, ∀ x ∈ 𝔐, ∀ y ∈ 𝔐, q (val (x * (1 * t (.inr h)) * y)) = g h * q (val (x * 1 * y))) {X : OrdinaryComplexParts O Ω} (fin : X.IsFin)
    (kill : ∀ z : Ω →₀ O, (∀ T ∈ z.support, T ∈ 𝔐) → (∀ j, HomologicalComplex.homologyMap (X.act z) j = 0) → q (lc O val z) = 0) :
    ∃ M : GeometricPointModule R L, Injective M.g ∧ M.Simple ∧ Coef M.g M.ρ (q ∘ val) (t ∘ .inl) ∧
      Sub (X.bc (M.g.comp q)).X (fun l => (X.bc (M.g.comp q)).op (t l)) (Sum.elim M.ρ fun h => M.g (g h) • 1) := by
  obtain ⟨e, mul⟩ := mul
  have o : form q (q ∘ val) t 1 = 1 := (form_single ..).trans (by simpa)
  have sm (r : O) (a) : form q (q ∘ val) t (r • a) = q r * form q (q ∘ val) t a := by
    induction a using MonoidAlgebra.induction_linear <;> simp [form_single, mul_add, mul_assoc, *]
  obtain ⟨σ, hσ⟩ := fin.hom
  obtain ⟨⟨k, V, f, ρ⟩, s, ker, sub⟩ := exists_md' o mul fin (fun l => σ (t l)) fun a z => by
    simpa [form_sum] using kill (∑ w ∈ a.coeff.support, .single (lift t w) (a.coeff w))
      (Submodule.sum_mem (Finsupp.supported O O (𝔐 : Set Ω)) fun w _ => Finsupp.single_mem_supported O _ (lift_mem mem w)) fun j => by
        refine Eq.trans (congrArg (HomologicalComplex.homologyMap · j) ?_) (ModuleCat.hom_ext (z j) : HomologicalComplex.homologyMap (ev (.id O) (fun l => σ (t l)) a : End X.X) j = 0)
        simp only [OrdinaryComplexParts.act, map_sum, Finsupp.linearCombination_single, ev_sum]
        exact Finset.sum_congr rfl fun w _ => congrArg _ (hσ ▸ FreeMonoid.hom_map_lift σ t w)
  have kf (r) : f r = 0 ↔ q r = 0 := (ModuleAnnihilators.alg_mem (M := ⟨k, V, f, ρ⟩)).symm.trans <| by
    simp only [ker, Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, sm]
    exact ⟨fun h => by simpa [o] using h 1 1, by simp +contextual⟩
  obtain ⟨f, rfl⟩ : ∃ f' : R →+* k, f'.comp q = f := ⟨q.liftOfSurjective su ⟨f, fun r => (kf r).2⟩, RingHom.liftOfRightInverse_comp ..⟩
  have rel (a b) (r : R) (h : ∀ x y, form q (q ∘ val) t (x * a * y) = r * form q (q ∘ val) t (x * b * y)) : ev (f.comp q) ρ a = f r • ev (f.comp q) ρ b := by
    obtain ⟨r, rfl⟩ := su r
    exact ((RingHom.sub_mem_ker_iff _).1 ((ker (a - r • b)).2 fun x y => by simp only [mul_sub, sub_mul, map_sub, mul_smul_comm, smul_mul_assoc, sm, h, sub_self])).trans (ModuleAnnihilators.ev_smul ..)
  have sc (h) : ρ (.inr h) = f (g h) • 1 := by
    simpa using rel (TowerConstituents.X O (.inr h)) 1 (g h) fun x y => by
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add _ _ a b => simp only [add_mul, mul_add, map_add, a, b]
      | single x r =>
        induction y using MonoidAlgebra.induction_linear with
        | zero => simp
        | add _ _ a b => simp only [mul_add, map_add, a, b]
        | single y s =>
          have := eig h _ (lift_mem mem x) _ (lift_mem mem y)
          rw [one_mul, mul_one] at this
          simp [TowerConstituents.X, form_single, this]; ring
  refine ⟨⟨k, V, f, ρ ∘ .inl⟩, (injective_iff_map_eq_zero f).2 (su.forall.2 fun r => (kf r).1), top_unique ((Eq.ge s).trans (Algebra.adjoin_le ?_)), ?_, ?_⟩
  · rintro _ ⟨l | h, rfl⟩
    exacts [Algebra.subset_adjoin ⟨l, rfl⟩, by dsimp only; rw [sc]; exact Subalgebra.smul_mem _ (one_mem _) _]
  · obtain ⟨v, n⟩ : ∃ v, ev (f.comp q) ρ e v ≠ 0 := DFunLike.ne_iff.1 fun z : ev (f.comp q) ρ e = 0 => by
      have := (ker e).1 z 1 1
      rw [mul, o] at this; simp at this
    obtain ⟨ℓ, n⟩ := Module.Projective.exists_dual_eq_one k n
    refine ⟨ev (f.comp q) ρ e v, ℓ ∘ₗ ev (f.comp q) ρ e, fun w => ?_⟩
    have := rel (e * .single (w.map .inl) 1 * e) e (q (val (lift (t ∘ .inl) w))) fun x y => by simp only [← mul_assoc, mul, form_single, lift_map, map_one, comp_apply]; ring
    simpa [n, ModuleAnnihilators.ev_single, lift_map] using congrArg (fun F => ℓ (F v)) this.symm
  · rw [show ρ = Sum.elim (ρ ∘ .inl) fun h => f (g h) • 1 from funext (Sum.rec (fun _ => rfl) sc), hσ] at sub
    exact sub

theorem sub_eqv {X Y : OrdinaryComplexParts k Ω} (h : X.Eqv Y) {t : L → Ω} {ρ : L → Module.End k V} : Sub X.X (fun l => X.op (t l)) ρ → Sub Y.X (fun l => Y.op (t l)) ρ := fun ⟨j, N, π, su, s⟩ => by
  obtain ⟨e, q⟩ := PurityFamilies.of_eqv (InductionComplexes.Eqv.symm h) j
  refine ⟨j, N.comap e.toLinearMap, π ∘ₗ e.toLinearMap, by rwa [Submodule.map_comp, Submodule.map_comap_eq_of_surjective e.surjective], fun l x m => ?_⟩
  change e.toLinearMap (PurityFamilies.hm j _ x) ∈ N ∧ π (e.toLinearMap (PurityFamilies.hm j _ x)) = _
  rw [q]; exact s l _ m

def endomorphismValue {Y : ArtinAllFields.OperatorCalculus.Cx R} (c : Vec Y j) : End Y →ₗ[R] R := ThetaCoefficients.matrixCoeffLinearMap c

variable {Y : ArtinAllFields.OperatorCalculus.Cx R} {op : Ω → (Y ⟶ Y)} {e : Ω →₀ R} {val : Ω → R}

theorem form_mul {Ω : Type*} [Ring Ω] {op : Ω → (Y ⟶ Y)} (hom : ∃ σ : Ω →+* End Y, ⇑σ = op) {e : Ω →₀ R} {val : Ω → R} (h : ∃ c : Vec Y j, c.IsProj (lc R op e) ∧ ∀ T, c.val (op T) = val T)
    {s} (supp : ∀ T ∈ e.support, T ∈ Subring.closure s) {q : O →+* R} (su : Surjective q) (t : L → Ω) (gen : ∀ T ∈ s, T ∈ Set.range t ∨ T = 0 ∨ ∃ r : R, op T = r • op 1) :
    ∃ e, ∀ x y, form q val t (x * e * y) = form q val t x * form q val t y := by
  obtain ⟨⟨σ, rfl⟩, c, pr, hv⟩ := And.intro hom h
  have sm (r : R) {f} (m : f ∈ (ev q (σ ∘ t)).range) : r • f ∈ (ev q (σ ∘ t)).range := by obtain ⟨⟨a, rfl⟩, r, rfl⟩ := And.intro m (su r); exact ⟨_, ModuleAnnihilators.ev_smul ..⟩
  obtain ⟨a, ha⟩ : ∑ T ∈ e.support, e T • σ T ∈ (ev q (σ ∘ t)).range := sum_mem fun T m => sm _ <| (Subring.closure_le (t := (ev q (σ ∘ t)).range.comap σ)).2 (fun T m => by
    obtain ⟨l, rfl⟩ | rfl | ⟨r, h⟩ := gen T m
    exacts [⟨_, TowerConstituents.ev_X l⟩, zero_mem _, Subring.mem_comap.2 (h ▸ sm r ⟨1, by simp⟩)]) (supp T m)
  have hl (w) : lift (σ ∘ t) w = σ (lift t w) := (FreeMonoid.hom_map_lift σ.toMonoidHom t w).symm
  have k (x) : form q val t x = endomorphismValue c (ev q (σ ∘ t) x) := by simp only [form_sum, ev_sum, map_sum, map_smul, hl, ← hv]; rfl
  refine ⟨a, fun x y => ?_⟩
  simp only [k, map_mul, ha]
  exact (InductionComplexes.proj_pair pr (InductionComplexes.cyc c (ev q (σ ∘ t) y)) (InductionComplexes.cocyc c (ev q (σ ∘ t) x))).trans (mul_comm ..)

def mid₂ (val : Ω → R) (a : L →₀ R) (t : L → Ω) (T : Ω) : R := ∑ y ∈ a.support, ∑ x ∈ a.support, a y * a x * val (t x * T * t y)

theorem move [IsLocalRing R] (hom : ∃ σ : Ω →* End Y, ⇑σ = op) (h : ∃ c : Vec Y j, c.IsProj (lc R op e) ∧ ∀ T, c.val (op T) = val T) (supp : ∀ T ∈ e.support, T ∈ 𝔐)
    (mul : ∀ x ∈ 𝔐, ∀ y ∈ 𝔐, residue R (val (x * y)) = residue R (val x) * residue R (val y)) (a : L →₀ R) {t : L → Ω} (mem : ∀ l, t l ∈ 𝔐)
    (ne : ∑ x ∈ a.support, residue R (a x) * residue R (val (t x)) ≠ 0) : ∃ (e : Ω →₀ R) (u : R), (∃ c : Vec Y j, c.IsProj (lc R op e) ∧ ∀ T, c.val (op T) = u * mid₂ val a t T) ∧
      (∀ T ∈ e.support, T ∈ 𝔐) ∧ u * mid₂ val a t 1 = 1 ∧ ∀ T ∈ 𝔐, residue R (u * mid₂ val a t T) = residue R (val T) := by
  obtain ⟨⟨σ, rfl⟩, c, pr, hv⟩ := And.intro hom h
  change ∀ T, endomorphismValue c (σ T) = _ at hv
  have o : val 1 = 1 := by rw [← hv, σ.map_one]; exact c.one
  have res (T) (m : T ∈ 𝔐) : residue R (mid₂ val a t T) = (∑ x ∈ a.support, residue R (a x) * residue R (val (t x))) ^ 2 * residue R (val T) := by
    simp only [mid₂, map_sum, map_mul, sq, Finset.sum_mul, Finset.mul_sum, mul _ (𝔐.mul_mem (mem _) m) _ (mem _), mul _ (mem _) _ m]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have r₁ := res 1 𝔐.one_mem
  rw [o, map_one, mul_one] at r₁
  obtain ⟨u, hu⟩ := ((residue_ne_zero_iff_isUnit _).1 (r₁.trans_ne (pow_ne_zero 2 ne))).exists_left_inv
  obtain ⟨Z, hZ⟩ : ∃ Z : End Y, ∀ T, Z * σ T * Z = ∑ y ∈ a.support, ∑ x ∈ a.support, (a y * a x) • σ (t x * T * t y) :=
    ⟨∑ x ∈ a.support, a x • σ (t x), fun T => by simp only [map_mul, Finset.mul_sum, Finset.sum_mul, smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul]⟩
  have k (T) : endomorphismValue c (Z * σ T * Z) = mid₂ val a t T := by simp only [hZ, map_sum, map_smul, hv]; rfl
  obtain ⟨e', s, he⟩ := (Finsupp.mem_span_image_iff_linearCombination R).1 (show Z * lc R σ e * (u • Z) ∈ Submodule.span R (σ '' 𝔐) by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum, Finset.sum_mul, smul_mul_assoc, mul_smul_comm, hZ, Finset.smul_sum, smul_smul]
    exact sum_mem fun T m => sum_mem fun _ _ => sum_mem fun _ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, 𝔐.mul_mem (𝔐.mul_mem (mem _) (supp T m)) (mem _), rfl⟩))
  have mv (A B E : Y ⟶ Y) (pr : c.IsProj E) (o : c.val (A ≫ B) = 1) : ∃ c' : Vec Y j, c'.IsProj (B ≫ E ≫ A) ∧ ∀ f, c'.val f = c.val (A ≫ f ≫ B) := by
    obtain ⟨α, β, h⟩ := pr.eq
    refine ⟨⟨_, _, InductionComplexes.cyc c A, InductionComplexes.cocyc c B, o⟩, ⟨fun i l => ((pr.above i l).postcomp A).precomp B, B.f _ ≫ α ≫ A.f _, B.f _ ≫ β ≫ A.f _, ?_⟩, fun _ => rfl⟩
    simp [h]; ext; simp
  replace k (T) : endomorphismValue c (u • Z * σ T * Z) = u * mid₂ val a t T := by simp only [smul_mul_assoc, map_smul, k, smul_eq_mul]
  obtain ⟨c', pr', hv'⟩ := mv Z (u • Z : End Y) _ pr (by rw [← hu, ← k, σ.map_one, mul_one]; rfl)
  exact ⟨e', u, ⟨c', (congrArg c'.IsProj he).mpr pr', fun T => (hv' _).trans (k T)⟩, s, hu, fun T m => by rw [map_mul, res T m, ← r₁, ← mul_assoc, ← map_mul, hu, map_one, one_mul]⟩

theorem Coef.move {g : R →+* k} {ρ ρ₁ : K → Module.End k V} {t} (h : Coef g ρ val t) {ι : L → K} {a : Pol R L} {u} (hu : u * mid₂ val a.coeff (lift (t ∘ ι)) 1 = 1) {E}
    (hE : E = ev g (ρ ∘ ι) a) (φ : FreeMonoid K → R) (one : φ 1 = 1) (c : ∀ w, E * lift ρ₁ w * E = g (φ w) • E) :
    ∃ (v : V) (f : V →ₗ[k] k), ∀ w, g (u * mid₂ val a.coeff (lift (t ∘ ι)) (lift t w)) = f (lift ρ w v) ∧ g (φ w) = f (lift ρ₁ w v) := by
  obtain ⟨v, ℓ, h⟩ := h
  have q (w) : g (u * mid₂ val a.coeff (lift (t ∘ ι)) (lift t w)) = g u * ℓ (E (lift ρ w (E v))) := by
    simp only [hE, mid₂, ev_sum, ← lift_map, ← MonoidHom.map_mul, g.map_mul, map_sum, h]
    simp [Finset.mul_sum, mul_assoc]
  replace c (w) : ℓ (E (lift ρ₁ w (E v))) = g (φ w) * ℓ (E v) := by simpa using congrArg (fun F => ℓ (F v)) (c w)
  have o := And.intro (q 1) (c 1)
  simp only [map_one, hu, one, one_mul] at o
  exact ⟨E v, g u • ℓ ∘ₗ E, fun w => ⟨q w, show _ = g u * ℓ (E (lift ρ₁ w (E v))) by rw [c, mul_left_comm, ← o.2, ← o.1, mul_one]⟩⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas.ArcCohomologyAlgebra
