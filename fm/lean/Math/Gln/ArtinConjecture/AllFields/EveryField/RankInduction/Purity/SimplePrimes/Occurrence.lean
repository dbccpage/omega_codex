import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Constituents
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Clear
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ThetaValues
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ConstituentModules
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.ProductConstituents
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ThetaRules
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Multiplicities.Semicontinuity
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.SimplePrimes
open CategoryTheory TensorProduct
open Pat (OO)
open HomologicalComplex (homologyMap)
variable {k κ R L H : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field κ] [IsAlgClosed κ] [CharZero κ] [CommRing R]

theorem exists_sub {V : Type} [AddCommGroup V] [Module k V] [Module.Finite k V] (σ : L ⊕ H → Module.End k V) (t : H → k) (cm : ∀ h l, Commute (σ (.inr h)) (σ l)) {x : V} (ne : x ≠ 0)
    (eg : ∀ h, σ (.inr h) x = t h • x) : ∃ (m : ℕ) (ρ : L → Module.End k (Fin (m + 1) → k)), Algebra.adjoin k (.range ρ) = ⊤ ∧ FaceLemmas.ProductConstituents.IsSubquotient₂ σ (Sum.elim ρ fun h => t h • 1) := by
  obtain ⟨N, hN⟩ : ∃ N : Submodule k V, ∀ x, x ∈ N ↔ ∀ h, σ (.inr h) x = t h • x := ⟨⨅ h, (σ (.inr h)).eigenspace (t h), by simp⟩
  have cm' (h a) : Commute (σ (.inr h)) (FreeAlgebra.lift k σ a) := by
    induction a with
    | grade0 r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right ..
    | grade1 l => simpa using cm h l
    | mul a b i j => rw [map_mul]; exact i.mul_right j
    | add a b i j => rw [map_add]; exact i.add_right j
  obtain ⟨Q, M, ⟨lt, -⟩, top⟩ := FaceLemmas.ProductConstituents.exists_top (FreeAlgebra.lift k σ) (N := N)
    (fun a x m => (hN _).2 fun h => by rw [← Module.End.mul_apply, (cm' h a).eq, Module.End.mul_apply, (hN x).1 m, map_smul]) (N.ne_bot_iff.2 ⟨x, (hN x).2 eg, ne⟩).bot_lt
  have e : (fun l => Q.r (σ l)) = Sum.elim (fun l => Q.r (σ (.inl l))) fun h => t h • 1 := by
    ext1 l; rcases l with l | h
    · rfl
    obtain ⟨c, e⟩ := Q.scalar _ (cm h)
    refine e.trans (congrArg (fun c : k => c • (1 : Module.End k _)) (by_contra fun n => lt.not_ge fun x m => (M.smul_mem_iff (sub_ne_zero.2 n)).1 ?_))
    have := top (c • 1 - FreeAlgebra.ι k (.inr h)) (by rw [map_sub, ← Q.r_eq, e, map_smul, map_one, sub_self]) x m
    rw [map_sub, map_smul, map_one, FreeAlgebra.lift_ι_apply] at this
    rwa [sub_smul, ← (hN x).1 m]
  refine ⟨Q.m, fun l => Q.r (σ (.inl l)), top_unique (Q.simple.ge.trans (Algebra.adjoin_le ?_)), e ▸ Q.isSubquotient_quotient⟩
  rw [e]
  rintro _ ⟨l | h, rfl⟩
  exacts [Algebra.subset_adjoin ⟨l, rfl⟩, Subalgebra.smul_mem _ (one_mem _) _]

theorem exists_up {A : Type} [Ring A] [Algebra R A] [Module.Finite R A] (q : Pol R L →ₐ[R] A) (su : Function.Surjective q) (g : R →+* k) (le : ∀ c, algebraMap R A c = 0 → g c = 0) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module k V) (_ : Module.Finite k V) (_ : Nontrivial V) (ρ : L → Module.End k V), Algebra.adjoin k (.range ρ) = ⊤ ∧ ∀ f, q f = 0 → ev g ρ f = 0 := by
  algebraize [g]
  have : Nontrivial (k ⊗[R] A) := by
    obtain ⟨P, hP⟩ : ∃ P : PrimeSpectrum R, P.1 = RingHom.ker g := ⟨⟨_, RingHom.ker_isPrime g⟩, rfl⟩
    obtain ⟨f, e⟩ : ∃ f : P.1.ResidueField →+* k, ∀ c, f (algebraMap R _ c) = g c :=
      ⟨_, Ideal.ResidueField.lift_algebraMap P.1 g hP.le fun c n => IsUnit.mk0 _ fun z => n (hP.ge z)⟩
    let := f.toAlgebra
    have : IsScalarTower R P.1.ResidueField k := .of_algebraMap_eq fun c => (e c).symm
    exact ModuleAnnihilators.nontrivial_up P.1.ResidueField k _ ((Module.mem_support_iff_nontrivial_residueField_tensorProduct P).1 (Module.mem_support_iff'.2
      ⟨1, fun c n z => n (hP.ge (le c ((Algebra.algebraMap_eq_smul_one c).trans z)))⟩))
  obtain ⟨V, _, _, fin, nt, ρ, h⟩ := ModuleAnnihilators.exists_simple k (k ⊗[R] A)
  let φ : Pol R L →+* Module.End k V := ρ.toRingHom.comp (Algebra.TensorProduct.includeRight.comp q).toRingHom
  obtain ⟨σ, e⟩ : ∃ σ, ev g σ = φ := ⟨fun l => φ (TowerConstituents.X R l), TowerConstituents.ext (fun r => (TowerConstituents.ev_C r).trans ((ρ.commutes _).symm.trans
    (congrArg ρ ((Algebra.TensorProduct.includeRight.comp q).commutes r).symm))) TowerConstituents.ev_X⟩
  replace e (f) : ev g σ f = ρ (1 ⊗ₜ q f) := RingHom.congr_fun e f
  have mem (f) : ev g σ f ∈ Algebra.adjoin k (.range σ) := by
    induction f using TowerConstituents.ind with
    | C r => rw [TowerConstituents.ev_C]; exact Subalgebra.algebraMap_mem ..
    | X l => rw [TowerConstituents.ev_X]; exact Algebra.subset_adjoin ⟨l, rfl⟩
    | add _ _ a b => rw [map_add]; exact add_mem a b
    | mul _ _ a b => rw [map_mul]; exact mul_mem a b
  refine ⟨V, _, _, fin, nt, σ, Algebra.eq_top_iff.2 (h.forall.2 fun z => ?_), fun f z => by rw [e, z, tmul_zero, map_zero]⟩
  induction z with
  | zero => rw [map_zero]; exact zero_mem _
  | tmul c a => obtain ⟨f, rfl⟩ := su a; rw [tmul_eq_smul_one_tmul, map_smul, ← e]; exact Subalgebra.smul_mem _ (mem f) c
  | add _ _ a b => rw [map_add]; exact add_mem a b

theorem exists_above (M : GeometricPointModule R L) {N : Ideal (Pol R L)} [N.IsTwoSided] (fin : Module.Finite R (_ ⧸ N)) (l : N ≤ M.ker) (g : R →+* k) (le : RingHom.ker M.g ≤ RingHom.ker g) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module k V) (_ : Module.Finite k V) (_ : Nontrivial V) (ρ : L → Module.End k V), Algebra.adjoin k (.range ρ) = ⊤ ∧ M.ker ≤ kerOf g ρ := by
  have : M.ker.IsTwoSided := inferInstanceAs (RingHom.ker (ev M.g M.ρ)).IsTwoSided
  have : Module.Finite R (_ ⧸ M.ker) := .of_surjective (Ideal.Quotient.factorₐ R l).toLinearMap (Ideal.Quotient.factor_surjective l)
  obtain ⟨V, _, _, a, b, ρ, s, h⟩ := exists_up (Ideal.Quotient.mkₐ R M.ker) Ideal.Quotient.mk_surjective g fun c z => le (ModuleAnnihilators.alg_mem.1 (Ideal.Quotient.eq_zero_iff_mem.1 z))
  exact ⟨V, _, _, a, b, ρ, s, fun f m => h f (Ideal.Quotient.eq_zero_iff_mem.2 m)⟩

theorem commute {Y : ArtinAllFields.OperatorCalculus.Cx R} {a b : Y ⟶ Y} (h : ArtinAllFields.OperatorCalculus.Htpy (b ≫ a) (a ≫ b)) (j) : Commute (S := Module.End R (Y.homology j)) (homologyMap a j).hom (homologyMap b j).hom := by
  have := h.some.homologyMap_eq j
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at this
  exact congrArg ModuleCat.Hom.hom this

variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D} {𝔶 𝔰 : Ideal (𝒰 (OO W) D.K n)}
  (𝔞 : LevelAlphabet 𝔱 S)

theorem ops_comm (τ) (g : 𝕋 (OO W) D.K n →+* R) (h l) : ArtinAllFields.OperatorCalculus.Htpy ((𝔱.fr n S).op τ g (𝔞.ops n l) ≫ (𝔱.fr n S).op τ g (𝔞.ops n (.inr h)))
    ((𝔱.fr n S).op τ g (𝔞.ops n (.inr h)) ≫ (𝔱.fr n S).op τ g (𝔞.ops n l)) := by
  rw [← ThetaCoefficients.op_mul, ← ThetaCoefficients.op_mul]
  refine Nonempty.map Homotopy.symm (?_ : ArtinAllFields.OperatorCalculus.Htpy _ _)
  rcases l with l | l
  · apply Sh.patchOp_htpy; exacts [ThetaCoefficients.isAE_comp_lim (g.comp (𝔱.fr n S).ι), (𝔞.letter n l).comm h.1.1.1 h.2]
  · exact (𝔱.fr n S).hecke_comm τ g l.1.1.1 h.1.1.1 l.2 h.2

theorem finite (dp : S.IsDeep) (𝔣 : Frame W n S) (𝔫) (g : 𝕋 (OO W) D.K n →+* k) (j) : Module.Finite k ((𝔣.cx (𝔣.ord 𝔫) g).homology j) :=
  (ThetaCoefficients.betti (𝔣 := 𝔣) (𝔫 := 𝔫) dp (g.comp 𝔣.ι)).elim fun _ h => (Sh.HomotopyMultiplicities.finite_homology h one_ne_zero j).1

theorem occurs_of (dp : S.IsDeep) {M : GeometricPointModule (𝕋 (OO W) D.K n) 𝔞.L} (h : 𝔞.OccursInTower ((𝔱.fr n S).ord 𝔱.𝔫) M) : ∃ j, (𝔱.fr n S).Occurs ((𝔱.fr n S).ord 𝔱.𝔫) M.g j := by
  obtain ⟨j, N, π, s, e⟩ := h.2
  have := finite dp (𝔱.fr n S) 𝔱.𝔫 M.g j
  obtain ⟨x, ne, h⟩ := FaceLemmas.ProductConstituents.IsSubquotient₂.eigen (σ := fun h : HIx S => (homologyMap ((𝔱.fr n S).op ((𝔱.fr n S).ord 𝔱.𝔫) M.g (𝔞.ops n (.inr h))) j).hom) (e := fun a => M.g ((uT _ _ n).rev a.1.1 a.2))
    (V' := M.V) ⟨N, π, s, fun h => e (.inr h)⟩ fun a b => commute (ops_comm 𝔞 _ _ a _) j
  exact ⟨j, x, ne, fun v m i => h (⟨v, m⟩, i)⟩

theorem alone (r : Ready 𝔱 A 𝔶 S) {b} (H : 𝔞.AtSeeds 𝔶 b) (h : Seed b 𝔶 S 𝔰) : 𝔞.Alone 𝔶 b (Cond.locus {} 𝔶 S) := fun P c l => by
  have le := h.toClear.locus_le r.unob TowerConstituents.std.valid ⟨h.prime, (sheet_le_all _).trans h.ge, le_rfl⟩
  have w : Btw (Cond.locus {} 𝔶 S) (Cond.locus {} 𝔶 S) 𝔰 := ⟨(TowerConstituents.nice r).prime, le_rfl, le⟩
  have a := r.unob.at_of_std TowerConstituents.std
  exact H.alone 𝔰 _ P h (h.toClear.inner w (r.unob.p_mem a).1 fun j => (r.unob.t_mem a j).1) c (l.trans (LevelAlphabet.P_mono r (h.toClear.nice ⟨h.prime, le, le_rfl⟩) w))
    (le_of_le_of_eq (Ideal.comap_mono l) LevelAlphabet.centre_P)

theorem special (r : Ready 𝔱 A 𝔶 S) (al : 𝔞.Alone 𝔶 (n + 1) (Cond.locus {} 𝔶 S)) {g : 𝕋 (OO W) D.K n →+* k} (g' : 𝕋 (OO W) D.K n →+* κ) {j} (o : (𝔱.fr n S).Occurs ((𝔱.fr n S).ord 𝔱.𝔫) g j)
    (rel : rel₀ _ n S ≤ RingHom.ker g) (w : g (uT _ _ n).w = 0) (le : RingHom.ker g ≤ RingHom.ker g') : (∃ j, (𝔱.fr n S).Occurs ((𝔱.fr n S).ord 𝔱.𝔫) g' j) ∧
    ∀ s : 𝒰 (OO W) D.K n →+* κ, RingHom.ker s = Cond.locus {} 𝔶 S → g' = s.comp (data _ _ n).toRingHom → 𝔞.Only g' (𝔞.val 𝔶 s) → hecke (Cond.locus {} 𝔶 S) ≤ RingHom.ker g := by
  have dp := TowerConstituents.deep r
  obtain ⟨M, oc, e⟩ : ∃ M : GeometricPointModule (𝕋 (OO W) D.K n) 𝔞.L, 𝔞.Occurs true (n + 1) M ∧ RingHom.ker M.g = RingHom.ker g := by
    have := finite dp (𝔱.fr n S) 𝔱.𝔫 g j
    obtain ⟨x, ne, eg⟩ := o
    obtain ⟨m, ρ, si, sub⟩ := exists_sub (fun l => (homologyMap ((𝔱.fr n S).op ((𝔱.fr n S).ord 𝔱.𝔫) g (𝔞.ops n l)) j).hom) (fun a => g ((uT _ _ n).rev a.1.1 a.2))
      (fun a b => commute (ops_comm 𝔞 _ _ a b) j) ne fun h => eg h.1.1 h.1.2 h.2
    refine ⟨⟨k, _, g, ρ⟩, ⟨si, sup_le (sup_le rel (Ideal.span_le.2 ?_)) ((Ideal.span_singleton_le_iff_mem _).2 w), j, sub⟩, rfl⟩
    rintro _ ⟨v, x, i, h, e, -⟩
    exact absurd (FlaggedLoci.blk_wt.1 e).1.2.1 i.2.not_ge
  obtain ⟨N, _, fin, -, hN⟩ := 𝔞.exists_ann dp true n (n + 1)
  obtain ⟨V, _, _, _, _, ρ, si, up⟩ := exists_above M fin ((hN M).1 oc).2 g' (e.le.trans le)
  have i : 𝔞.OccursInTower ((𝔱.fr n S).ord 𝔱.𝔫) ⟨κ, V, g', ρ⟩ := ⟨si, ((hN ⟨κ, V, g', ρ⟩).2 ⟨si, ((hN M).1 oc).2.trans up⟩).sub⟩
  refine ⟨occurs_of 𝔞 dp i, fun s ks eg only => ?_⟩
  have N := TowerConstituents.nice r
  have eρ : ρ = fun l => algebraMap κ _ (RingHom.id κ (𝔞.val 𝔶 s l)) := funext (only ⟨κ, V, g', ρ⟩ (.id κ) rfl i)
  rw [eρ, ← g'.id_comp, TowerConstituents.kerOf_char, eg, TowerConstituents.kerOf_eq r ⟨N.prime, le_rfl, N.le, N.avoids⟩ ks] at up
  rw [← e, ← TowerConstituents.centre_ker, ← LevelAlphabet.centre_P (𝔞 := 𝔞) (𝔶 := 𝔶)]
  exact Ideal.comap_mono (al _ ⟨M, oc, rfl⟩ up)

end ArtinAllFields.EF.RankInduction₂.Purity₃.SimplePrimes
