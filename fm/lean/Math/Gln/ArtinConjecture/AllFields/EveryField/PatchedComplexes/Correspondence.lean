import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.ValueDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Charts
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Filling.FlagAlgebra
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.SolutionCorrespondence
open ArtinSoluble ArtinSoluble.CA IsLocalRing RankInduction₂ Gal
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {W R R' : Type} [CommRing W] [IsScal p W] [CommRing R] [CommRing R'] {S : F.Lev}

structure IsDat (P : GPt F n R) (d : RankInduction₂.Dat F n R) : Prop where
  δ : ∀ v g i, d.δ v g i = P.δ v.1 i g
  η : ∀ v, d.η v = P.η v.1
  a : ∀ v i, d.a v i = (P.mat (frob v.1) - 1).charpoly.coeff i

theorem res_one [IsLocalRing R] {y : Mat n R} (h : ∀ i k, (y - 1) i k ∈ maximalIdeal R) : y.map (residue R) = 1 := by
  rw [← (residue R).mapMatrix.map_one]; exact Matrix.ext fun i k => Ideal.Quotient.eq.2 (h i k)

open ArtinAllFields.EisensteinLadder.FlagFilling in
theorem exists_flags [IsCNL R] [Algebra ℤ_[p] R] [Algebra W R] {P : RankInduction₂.Sol F n R} (h : RankInduction₂.IsSol S P) (hp : ¬ IsUnit (p : R)) (m : ∀ a, P.co a ∈ maximalIdeal R)
    {𝔠 : RankInduction₂.Cond F} (fl : ∀ r, 𝔠.Eqn W P.toLoc r → r = 0) :
    ∃ k η, Sh.IsRep S ⟨P.t, P.x, k, η⟩ ∧ IsDat ⟨P.t, P.x, k, η⟩ P.dat ∧ ∀ v ∉ S.primes, η v = 0 := by
  have ht : ∀ j, P.t j ∈ maximalIdeal R := fun j => m (.loc (.t j))
  have key (v : F.Prime) : ∃ k, IsUni (!up v) k ∧ (¬ Wild v → k = 1) ∧
      ∀ (w : Wild v) (g : Dec v) δ θ, ArtinAllFields.EisensteinLadder.FlagFilling.IsTri (up v) (P.c ⟨v, w⟩ g) δ θ → ArtinAllFields.EisensteinLadder.FlagFilling.IsTri (up v) (unipotentConj P.t k (P.x g)) δ θ := by
    by_cases w : Wild v; swap; · exact ⟨1, uni_one, fun _ => rfl, (absurd · w)⟩
    obtain ⟨U, hU⟩ : IsUnit (TriangularMonoid.of P.t (P.j ⟨v, w⟩)) := unit_gt ht (by
      have : IsUnit (toMat P.t (P.j ⟨v, w⟩).y).det := .of_map (residue R) _ (by
        rw [RingHom.map_det, RingHom.mapMatrix_apply, map_toMat, res_one fun i k => m (.j ⟨v, w⟩ (.y i k)), toMat_one]; simp)
      exact (ArtinAllFieldsProofs.YGroup1.twisted_isUnit_iff_isUnit_det P.t).2 this)
    obtain ⟨k, u, -, c⟩ := ArtinAllFields.EisensteinLadder.FlagFilling.exists_flag ht (up := up v) U⁻¹ uni_one
    refine ⟨k, u, (absurd w ·), fun _ g δ θ t => ?_⟩
    have e : U * TriangularMonoid.of P.t (P.c ⟨v, w⟩ g) = TriangularMonoid.of P.t (P.x g) * U := by rw [hU]; exact (h.frame ⟨v, w⟩ g).symm
    have := c (P.c ⟨v, w⟩ g) δ θ (by
      rwa [(uconj_eq_iff (up := true) (t := P.t) (g := P.c ⟨v, w⟩ g) (β := P.c ⟨v, w⟩ g) uni_one).2 (Commute.one_right (TriangularMonoid.of P.t (P.c ⟨v, w⟩ g)))])
    rwa [inv_inv, e, Units.mul_inv_cancel_right] at this
  choose k u k1 c using key
  have tr (v : WildPrime F) (g : Dec v.1) : ∃ θ, ArtinAllFields.EisensteinLadder.FlagFilling.IsTri (up v.1) (unipotentConj P.t (k v) (P.x g)) (P.δ v g) θ ∧ (g.1 ∈ Tors v.1 → ∀ j, θ j = 0) := by
    have un (j) : IsUnit (aft j (P.δ v g)) := IsUnit.prod_iff.2 fun i _ =>
      isUnit_of_mem_nonunits_one_sub_self _ ((sub_mem_comm_iff (H := maximalIdeal R)).1 (m (.loc (.par (.δ v g i)))))
    exact ⟨_, c v v.2 g _ _ ⟨fun i l o => fl _ (.tri v g i l o), fun i => sub_eq_zero.1 (fl _ (.chr v g i)),
      fun j => (Ring.mul_inverse_cancel_left _ _ (un j)).symm⟩, fun t j => mul_eq_zero_of_right _ (fl _ (.tors v g j t))⟩
  choose θ tr z using tr
  refine ⟨k, fun v => if w : Wild v then 0 else P.η ⟨v, w⟩, ⟨⟨h.rep.one, h.rep.mul, fun i l => ?_, fun j => h.rep.cont (.e j), h.unr, u, k1,
    fun v w g m => (tr ⟨v, w⟩ ⟨g, m⟩).tri, fun v w g m => ⟨fun i => ((tr ⟨v, w⟩ ⟨g, m.1⟩).diag i).trans ((h.chr ⟨v, w⟩ i).tors _ m),
      funext fun j => ((tr ⟨v, w⟩ ⟨g, m.1⟩).e j).trans (mul_eq_zero_of_right _ (z ⟨v, w⟩ _ m j))⟩⟩, fun v => ?_, hp, fun g i l => m (.x g (.y i l)), fun v i => ?_⟩,
    ⟨fun v g i => ((tr v g).diag i).symm, fun v => by simp [v.2, Sol.dat], fun _ _ => rfl⟩, fun v hv => dite_eq_left_iff.2 fun w => h.η_zero _ hv⟩
  · simpa [ElementCoordinate.val] using (h.rep.cont (.y i l)).add (.const ((1 : Mat n R) i l))
  · simp only [dif_neg v.2]; exact h.chart ⟨_, v.2⟩
  · dsimp only; split_ifs with w; exacts [not_isUnit_zero, m (.η ⟨v, w⟩ i)]

theorem exists_rep [IsCNL R] [Algebra ℤ_[p] R] [Algebra W R] (f : 𝒰 W F n →ₐ[W] R) [IsLocalHom f] {𝔠 : RankInduction₂.Cond F} (le : 𝔠.all W n S ≤ RingHom.ker f) :
    ∃ P : GPt F n R, P.t = ((uS W F n).map f).t ∧ P.x = ((uS W F n).map f).x ∧ Sh.IsRep S P ∧ IsDat P ((uT W F n).map (f.comp (data W F n))) ∧
      ∀ v ∉ S.primes, P.η v = 0 := by
  have lo : IsLocalHom (algebraMap W R) := ⟨fun a u => by rw [← f.commutes] at u; simpa using (u.of_map f _).map (Ser.const W)⟩
  have z := (Ideal.map_eq_bot_iff_le_ker f).2 (le_sup_right.trans le)
  rw [Cond.map_ideal] at z
  obtain ⟨k, η, a, b, c⟩ := exists_flags (W := W) (𝔠 := 𝔠) ((sols_le_ker f).1 (le_sup_left.trans le)) (fun u => IsScal.p_mem (O := W) (lo.1 _ (by simpa)))
    (fun a => by rw [show ((uS W F n).map f).co a = _ from RankInduction₂.Rep.sol_co_map f.toRingHom _ a]; exact fun u => RankInduction₂.Rep.universalSolution_coord_mem_maximalIdeal a (u.of_map f _)) (Ideal.span_eq_bot.1 z)
  rw [show ((uS W F n).map f).dat = _ from Sol.dat_map _ f.toRingHom, ← map_data] at b
  exact ⟨_, rfl, rfl, a, b, c⟩

theorem isSeedAt_map {P : GPt F n R} {Q : GPt F n R'} {f : R →+* R'} {𝔰 : Ideal R'} [𝔰.IsPrime] (s : Function.Surjective f) (h : IsSeedAt S P (𝔰.comap f))
    (t : Q.t = f ∘ P.t) (x : Q.x = fun g => (P.x g).map f) : IsSeedAt S Q 𝔰 := by
  obtain ⟨-, ht, ⟨c, hc, sp⟩, y, e, h⟩ := h
  let q := Ideal.quotientMap 𝔰 f le_rfl
  refine ⟨‹_›, t ▸ ht, ⟨f c, hc, fun m => ?_⟩, y.map q, fun g i => (congrArg q (e g i)).trans (by rw [GPt.χ, GPt.χ, x]; rfl), ?_⟩
  · choose a ha using fun i k => s (m i k)
    let L : Mat n R →ₛₗ[f] Mat n R' := ⟨⟨f.mapMatrix, map_add _⟩, fun _ _ => by ext; simp⟩
    rw [← show L (.of a) = m from Matrix.ext ha, ← L.map_smulₛₗ]
    exact (Submodule.span_le (p := .comap L (.span R' (Set.range fun g => (Q.x g).y))) (s := Set.range fun g => (P.x g).y)).2
      (Set.range_subset_iff.2 fun g => Submodule.subset_span (s := Set.range fun g => (Q.x g).y) ⟨g, by rw [x]; rfl⟩) (sp (.of a))
  · rwa [show RingHom.ker (y.map q) = RingHom.ker y from RingHom.ker_comp_of_injective _ Ideal.quotientMap_injective]

open Polynomial in
theorem IsDat.rev [Nontrivial R] {P : GPt F n R} {d} (h : IsDat P d) (v i) : d.rev v i = (P.mat (frob v.1)).charpolyRev.coeff i := by
  have : d.Q v = (P.mat (frob v.1) - 1).charpoly := by
    rw [(Matrix.charpoly_monic _).as_sum, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, Finset.sum_range]; simp only [Dat.Q, RankInduction₂.poly, h.a]
  rw [Dat.rev, this, ← (Matrix.scalar _).map_one, Matrix.charpoly_sub_scalar, ← Matrix.reverse_charpoly]; simp [comp_assoc, reverse]

variable (𝔣 : RankInduction₂.Frame W n S) (g : 𝕋 (Pat.OO W) F n →+* R)

theorem tame_of {v : F.Prime} (h : v ∉ S.primes) : ¬ Wild v := fun w => h (S.mem_primes.2 (S.isLevel.2 w))

instance local_ι : IsLocalHom 𝔣.ι := by
  obtain ⟨e, h⟩ := RankInduction₂.Fr.frame_equiv 𝔣
  exact ⟨fun a u => by rwa [h, isUnit_map_iff, isUnit_map_iff] at u⟩

theorem eig_coeff (v : TamePrime F) (i) : ((MC.eig 𝔣 g).hecke v.1).coeff i = g ((uT _ F n).rev v i) := by
  simp only [MC.eig, dif_neg v.2, Polynomial.coeff_map]; rfl

theorem eig_map (f : R →+* R') : (MC.eig 𝔣 g).map f = MC.eig 𝔣 (f.comp g) :=
  congrArg (Eig.mk _) (funext fun v => by dsimp only [MC.eig]; split_ifs; exacts [Polynomial.map_zero _, Polynomial.map_map ..])

open scoped ArtinAllFields.EF.RankInduction₂.Fr

theorem eig_datum : (MC.eig 𝔣 g).toDatum = 𝔣.y.map ((g.comp 𝔣.ι).comp (RankInduction₂.Fr.const _)) := by
  rw [← show (Sh.lim 𝔣.Λ).comp (algebraMap 𝔣.Λ _) = RankInduction₂.Fr.const _ from RingHom.ext fun a => Sh.lim_red (Λ := 𝔣.Λ) fun _ => a]; rfl

theorem eig_small [IsLocalHom g] : (MC.eig 𝔣 g).Small := by
  rw [eig_datum]
  have l : IsLocalHom ((g.comp 𝔣.ι).comp (RankInduction₂.Fr.const _)) := inferInstance
  exact ⟨fun i a u => 𝔣.small.δ i a (l.1 _ (by rw [RingHom.map_sub, RingHom.map_one]; exact u)), fun v i u => 𝔣.small.η v i (l.1 _ u)⟩

theorem p_mem [IsLocalHom g] : ¬ IsUnit (p : R) := fun u =>
  IsScal.p_mem (O := Pat.OO W) (by simpa using (IsUnit.of_map g (p : 𝕋 (Pat.OO W) F n) (by simpa)).map (Ser.const _))

theorem eig_of [Nontrivial R] [IsLocalHom g] {P : GPt F n R} (h : IsDat P ((uT _ F n).map g)) (rel : rel₀ _ n S ≤ RingHom.ker g) : (MC.eig 𝔣 g).BelongsTo₂ P := by
  have rev (v i) := (RankInduction₂.Fr.map_rev g (P := uT _ F n) (P' := (uT _ F n).map g) (v := v) (fun _ => rfl) i).trans (h.rev v i)
  refine ⟨eig_small 𝔣 g, fun v w a m i => ?_, fun v => ?_, fun v i => ?_,
    fun v hv => Polynomial.ext fun i => (eig_coeff 𝔣 g ⟨v, tame_of hv⟩ i).trans (rev _ i)⟩ <;> rw [eig_datum]
  · exact ((RingHom.sub_mem_ker_iff g).1 (rel (𝔣.δ ⟨v, w⟩ ⟨a, m⟩ i))).trans (h.δ ⟨v, w⟩ ⟨a, m⟩ i)
  · exact (funext fun i => congrArg g (𝔣.η v i)).trans (h.η ⟨_, v.2⟩)
  · exact (congrArg g (𝔣.s v i)).trans (by simp [rev])
end ArtinAllFields.EF.Sh.SolutionCorrespondence
