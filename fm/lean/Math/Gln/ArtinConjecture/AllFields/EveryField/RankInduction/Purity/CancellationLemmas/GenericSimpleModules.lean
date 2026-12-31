import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ConstituentModules
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ModuleAnnihilators.PrimeIdeals
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.CancellationLemmas₂
open Function
variable {R B L : Type} [CommRing R] [CommRing B] {Φ Ψ : GeometricPointModule R L → Prop}

theorem factor {C : Type} [CommRing C] {q : R →+* B} (h : Surjective q) {f : R →+* C} (l : RingHom.ker q ≤ RingHom.ker f) : ∃ φ : B →+* C, φ.comp q = f :=
  ⟨_, q.liftOfRightInverse_comp _ (rightInverse_surjInv h) ⟨f, l⟩⟩

def HasGen (Φ : GeometricPointModule R L → Prop) : Prop := ∃ (ι : Type) (_ : Fintype ι) (M : ι → GeometricPointModule R L), (∀ i, Φ (M i)) ∧ ∀ M', Φ M' → ∃ i, (M i).ker ≤ M'.ker

theorem HasGen.or : HasGen Φ → HasGen Ψ → HasGen fun M => Φ M ∨ Ψ M := fun ⟨_, _, M, a, b⟩ ⟨_, _, N, c, d⟩ =>
  ⟨_, inferInstance, Sum.elim M N, Sum.rec (fun i => .inl (a i)) fun i => .inr (c i), fun _ h => Sum.exists.2 (h.imp (b _) (d _))⟩

theorem rel_of_le {M M' : GeometricPointModule R L} (le : M.ker ≤ M'.ker) {ι : Type} [Fintype ι] {c : ι → R} {a : ι → L} {l} (h : M.ρ l = ∑ i, M.g (c i) • M.ρ (a i)) :
    M'.ρ l = ∑ i, M'.g (c i) • M'.ρ (a i) := by
  have := @le (.single (.of l) 1 - ∑ i, .single (.of (a i)) (c i))
  simp only [RingHom.sub_mem_ker_iff, map_sum, ModuleAnnihilators.ev_single, FreeMonoid.lift_eval_of, map_one, one_smul] at this
  exact this h

theorem finite_quot {A A' : Type} [Ring A] [Ring A'] [Algebra R A] [Algebra R A'] (f : A →ₐ[R] A') (su : Surjective f) {I : Ideal A} {J : Ideal A'} [I.IsTwoSided]
    [J.IsTwoSided] [Module.Finite R (A ⧸ I)] (l : I ≤ J.comap f) : Module.Finite R (A' ⧸ J) :=
  .of_surjective (Ideal.quotientMapₐ J f l).toLinearMap ((Ideal.Quotient.mk_surjective.comp su).forall.2 fun a => ⟨Ideal.Quotient.mk _ a, rfl⟩)

variable (N : Ideal (Pol R L)) [N.IsTwoSided] [Module.Finite R (Pol R L ⧸ N)]

theorem hasGen_noeth [IsNoetherianRing R] : HasGen fun M : GeometricPointModule R L => M.Simple ∧ N ≤ M.ker := by
  by_contra no
  obtain ⟨P, le, _, no, pr⟩ := ModuleAnnihilators.exists_prime N (fun I => ∃ (ι : Type) (_ : Fintype ι) (M : ι → GeometricPointModule R L), (∀ i, (M i).Simple ∧ N ≤ (M i).ker) ∧
      ∀ M' : GeometricPointModule R L, M'.Simple ∧ I ≤ M'.ker → ∃ i, (M i).ker ≤ M'.ker) (by
    rintro I J K ⟨_, _, M, a, b⟩ ⟨_, _, M', c, d⟩ mul
    refine ⟨_, inferInstance, Sum.elim M M', Sum.rec a c, fun V h => Sum.exists.2 (Or.imp (fun l => b V ⟨h.1, l⟩) (fun l => d V ⟨h.1, l⟩) ?_)⟩
    by_contra n
    simp only [not_or, SetLike.not_le_iff_exists] at n
    obtain ⟨⟨x, i, hx⟩, y, j, hy⟩ := n
    obtain ⟨z, n⟩ := ModuleAnnihilators.prime h.1 hx hy
    exact n (mul_assoc x z y ▸ h.2 (mul x i _ (J.mul_mem_left z j)))) no
  refine no ⟨Empty, inferInstance, Empty.elim, (·.elim), fun V h => (no ?_).elim⟩
  have := finite_quot (AlgHom.id R (Pol R L)) surjective_id (I := N) (J := P) le
  obtain ⟨M, s, e⟩ := exists_simple_module_ker_eq P pr fun n m => by
    have := ModuleAnnihilators.alg_mem (M := V) (r := n)
    rw [map_natCast, map_natCast, Nat.cast_eq_zero] at this
    exact this.1 (h.2 m)
  exact ⟨Unit, inferInstance, fun _ => M, fun _ => ⟨s, le_trans le e.ge⟩, fun _ h => ⟨(), e.le.trans h.2⟩⟩

theorem hasGen (_ : IsNoetherianRing (R ⧸ centre N)) : HasGen fun M : GeometricPointModule R L => M.Simple ∧ N ≤ M.ker := by
  obtain ⟨B, _, _, _, su, ke⟩ : ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B) (_ : IsNoetherianRing B), Surjective (algebraMap R B) ∧ RingHom.ker (algebraMap R B) ≤ centre N :=
    ⟨R ⧸ centre N, inferInstance, inferInstance, ‹_›, Ideal.Quotient.mk_surjective, Ideal.mk_ker.le⟩
  obtain ⟨f, hf⟩ : ∃ f : Pol R L →ₐ[R] Pol B L, ∀ w r, f (.single w r) = .single w (algebraMap R B r) := ⟨MonoidAlgebra.mapAlgHom _ (Algebra.ofId R B), by simp⟩
  let up (M : GeometricPointModule B L) : GeometricPointModule R L := M.on (M.g.comp (algebraMap R B)) M.ρ
  have ker (M) : (up M).ker = M.ker.comap f := by
    refine Ideal.ext fun x => Eq.congr_left (?_ : ev (M.g.comp (algebraMap R B)) M.ρ x = ev M.g M.ρ (f x))
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp only [map_zero]
    | add _ _ a b => simp only [map_add, a, b]
    | single w r => rw [hf, ModuleAnnihilators.ev_single, ModuleAnnihilators.ev_single]; rfl
  obtain ⟨N', _, le, ge⟩ : ∃ N' : Ideal (Pol B L), N'.IsTwoSided ∧ N ≤ N'.comap f ∧ ∀ M, N ≤ (up M).ker → N' ≤ M.ker :=
    ⟨⨅ M : {M // N ≤ (up M).ker}, M.1.ker, inferInstance, by rw [Ideal.comap_iInf]; exact le_iInf fun M => M.2.trans (ker _).le, fun M h => iInf_le_of_le ⟨M, h⟩ le_rfl⟩
  have := finite_quot f (fun x => by
    change x ∈ f.range
    induction x using MonoidAlgebra.induction_linear with
    | zero => exact zero_mem _
    | add _ _ a b => exact add_mem a b
    | single w r => obtain ⟨r, rfl⟩ := su r; exact ⟨_, hf w r⟩) le
  have := Module.Finite.of_restrictScalars_finite R B (Pol B L ⧸ N')
  obtain ⟨ι, _, M, a, b⟩ := hasGen_noeth N'
  refine ⟨ι, ‹_›, fun i => up (M i), fun i => ⟨(a i).1, (le.trans (Ideal.comap_mono (a i).2)).trans (ker _).ge⟩, fun V h => ?_⟩
  obtain ⟨V, rfl⟩ : ∃ V', up V' = V := by
    obtain ⟨φ, e⟩ := factor su (f := V.g) fun r m => ModuleAnnihilators.alg_mem.1 (h.2 (ke m))
    exact ⟨V.on φ V.ρ, congrArg (V.on · V.ρ) e⟩
  simp only [ker]
  exact (b V ⟨h.1, ge V h.2⟩).imp fun _ => Ideal.comap_mono

end ArtinAllFields.EF.RankInduction₂.Purity₃.CancellationLemmas₂
