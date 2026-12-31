import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ArcLemmas.Defs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EdgeLemmas.Geometry
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Interior
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.PerfectComplexes.StepFunctionsDense
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.FlaggedLoci.ConditionIdeals
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas
open CategoryTheory IsLocalRing Gal Filter Function
open Pat (OO ultraLimitHom StageIndex₂)
open Ex (OrdinaryComplexParts Unital emap)
open ArtinSoluble.CA (IsCNL)
variable {p : ℕ} [Fact p.Prime] {W R B : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing R] [CommRing B] {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔦 : Ideal (𝒰 (OO W) D.K n)}
namespace ArcSiteLemmas
open scoped Classical
open scoped EdgeLemmas
variable {W₀ : Type} [CommRing W₀] [Algebra ℤ_[p] W₀] [IsCoef p W₀] [Algebra W₀ W] {𝒪 : OrdTh D.E W₀} {𝔰 : Ideal (𝒰 (OO W) D.K n)} {ν : NumberedSplittingAlgebra (𝔱.fr n S)}

namespace GenericPointSeparation
theorem place_mem_of_mem_set {v : D.K.Prime} : 𝔱.𝔫.pl v 0 ∈ 𝔱.V.set → v.place ∈ D.V := fun ⟨u, e⟩ => by
  have w : Wild v := (𝔱.𝔫.stagePlace_wild v 0).1.1 (by rw [← e, ← 𝔱.V.pl_eq u 0]; exact (𝔱.𝔫.stagePlace_wild _ 0).1.2 (𝔱.V.idx u).1.2)
  obtain rfl : (𝔱.V.idx u).1.1 = v :=
    (𝔱.𝔫.existsUnique_prime fun _ => 𝔱.𝔫.pl v 0).unique (.of_forall fun m => (𝔱.V.pl_eq u m).trans e) (.of_forall fun m => (𝔱.𝔫.stagePlace_wild _ m).2.2 w)
  exact (𝔱.V.idx u).2

theorem part_drop (χ : S.H →* R) {P Q : S.primes → Prop} {a} (h : ∀ v, Q v → χ (S.part {v} a) = 1) : χ (S.part {v | P v ∧ ¬ Q v} a) = χ (S.part {v | P v} a) := by
  have : S.part {v | P v} a = S.part {v | P v ∧ ¬ Q v} a * ∏ v with P v ∧ Q v, S.part {v} a := S.ext_proj fun u => by
    by_cases x : P u <;> by_cases y : Q u <;> simp [S.proj_part, x, y]
  rw [this, map_mul, map_prod, Finset.prod_eq_one fun v m => h v (Finset.mem_filter.1 m).2.2, mul_one]

variable (σ : EdgeLemmas.Site 𝒪 𝔰 ν)

def chr (i : Fin (n + 1)) : S.H →* σ.G := ((σ.γ.comp σ.f).comp (Sh.lim _)).toMonoidHom.comp ((Units.coeHom _).comp (ν.y.st.δ i))

theorem exists_numbers : ∃ ψ, Numbers S ((uS (OO W) D.K n).dat.map σ.j) ψ ∧ (∀ i a, algebraMap σ.Z σ.G (ψ i a) = chr σ i a) ∧
    ∀ (v : Sh.Tame S) i, chr σ i v.φ - σ.u (((uS _ _ n).x (frob v.1.1)).y i i) ∈ maximalIdeal _ := by
  have k (i a) : chr σ i a = σ.γ (σ.f (ultraLimitHom _ fun _ => (ν.y.δ i a).1)) := congrArg (fun a => σ.γ (σ.f a)) (Sh.lim_red ν.Λ fun _ => (ν.y.δ i a).1)
  exact σ.numbers.imp fun ψ h => ⟨h.1, fun i a => by rw [k, σ.γ_eq, h.2], fun v i => by rw [k]; exact σ.diag v i⟩

variable (𝔱 𝒪) in
theorem jumps (y : IsBase A 𝔶) : ∀ᶠ S in high A, ∀ (ν : NumberedSplittingAlgebra (𝔱.fr n S)) b 𝔰 (σ : EdgeLemmas.Site 𝒪 𝔰 ν) (J : Finset (Fin (n + 1))) (K : Ideal σ.G), Seed b 𝔶 S 𝔰 →
    (∀ a ∈ S.U, a ∈ ClearPoints.deep S → ∏ i ∈ J, chr σ i a - 1 ∈ K) → ∀ j : Fin n, ¬ (j.castSucc ∈ J ↔ j.succ ∈ J) → σ.u ((uS _ _ n).t j) ∈ K := by
  filter_upwards [jump y] with S H ν b 𝔰 σ J K s one j ne
  obtain ⟨ψ, nb, e, dg⟩ := exists_numbers σ
  have u (r) : algebraMap σ.Z σ.G (σ.j r) = σ.u r := RingHom.congr_fun σ.u_eq r
  have q : ((maximalIdeal σ.G).comap (algebraMap σ.Z _)).IsPrime := inferInstance
  have c : ((maximalIdeal σ.G).comap (algebraMap σ.Z _)).comap σ.j = 𝔰 := by rw [Ideal.comap_comap, σ.u_eq, σ.centre]
  have := H σ.Z σ.j ψ _ σ.loc_j (fun r m => σ.inj ((u r).trans (Eq.trans (σ.ker m) (map_zero _).symm))) nb q (c.trans_le s.le) (fun j => c.ge ((zero_condition_all_le_iff.1 (s.zero_condition_all_le .univ)).2 j trivial))
    (fun v m w i => by rw [Ideal.mem_comap, map_sub, e, u]; exact dg ⟨⟨v, m⟩, w⟩ i) J {a | a ∈ S.U ∧ a ∈ ClearPoints.deep S} (fun _ h => h.1) fun _ => And.intro
  obtain ⟨x, un, m⟩ := (EF.mem_sat q).1 (this.ge (EF.le_sat q (Ideal.subset_span ⟨j, ne, rfl⟩)))
  rw [← K.unit_mul_mem_iff_mem (not_not.1 un), ← u, ← map_mul]
  refine (Ideal.span_le (I := K.comap (algebraMap σ.Z _))).2 (Set.forall_mem_image.2 fun a h => Ideal.mem_comap.2 ?_) m
  simpa only [map_sub, map_one, map_prod, e] using one a h.1 h.2

theorem chr_diag (i a) : residue _ (σ.u (((uS _ _ n).x (S.out (S.art a))).y i i)) = residue _ (chr σ i a) := by
  obtain ⟨P, -, x, -, -, ab⟩ := σ.rep
  have e (a) : ((σ.x.map σ.γ).chr (S.emb i a)).1 = chr σ i a := congrArg (fun a => σ.γ (σ.f a)) <|
    (Sh.PerfectComplexOperators.under_chr σ.under (S.emb i a)).trans ((Fintype.prod_eq_single i fun k ne => by simp [Fld.Lev.Sd.emb_apply, ne]).trans (by rw [Fld.Lev.Sd.emb_apply, if_pos rfl]; rfl))
  have d : (P.map (algebraMap σ.Z σ.G)).χ i (S.out (S.art a)) = σ.u (((uS _ _ n).x (S.out (S.art a))).y i i) := by rw [← σ.u_eq, GPt.χ, GPt.map_x, x]; rfl
  rw [← d, ← e]
  refine (Ideal.Quotient.eq.2 (ab.diag _ i)).trans ?_
  rw [S.toCl_out]
  have := (Fld.Lev.IU_le_ker_iff (x := (σ.x.map σ.γ).map (residue _)) (i := i)).1 (fun r m => (residue_eq_zero_iff _).2 (map_nonunit σ.γ _ (σ.chain.seed.eis_le (Fld.Lev.IU_le_eis_ideal i m))))
    (S.sec (S.art a) / a) (by rw [S.mem_U, map_div, (ArtinAllFields.BaseChange₃.hypU_of_full σ.chain.large.toFull).artin_section, div_self'])
  rw [map_div, map_div, div_eq_one] at this
  exact congrArg Units.val this

theorem chr_block {Z} {q : σ.G →+* R} (le : (zeroSetCondition D b Z).all (OO W) n S ≤ RingHom.ker (q.comp σ.u)) {h : b + D.N ≤ n + 1} {a : S.H} (un : 𝔱.𝔫.IsUnitAt 𝔱.V.set a) (i : Fin (n + 1)) (v : S.primes)
    (m : (block 𝔱 h).Has (𝔱.𝔫.pl v 0) i) : q (chr σ i (S.part {v} a)) = 1 := by
  obtain ⟨ψ, nb, e, -⟩ := exists_numbers σ
  obtain ⟨g, k, eq⟩ := un v m.1
  have V := place_mem_of_mem_set m.1
  let w : WildPrime D.K := ⟨v, ClearPoints.wild_of_V V⟩
  let d : Dec w.1 := ⟨⟨g, k.2⟩, v.1.place.I_le_D k.1⟩
  have rel {x y} (e : (zeroSetCondition D b Z).Eqn (OO W) (uS (OO W) D.K n).toLoc (x - y)) := (RingHom.sub_mem_ker_iff _).1 (le (Ideal.mem_sup_right e.mem))
  have ep (h) : q.comp σ.u (epow (OO W) d.1 h) = 1 := (rel (by simpa only [map_sub, map_one, epow] using Cond.Eqn.modp (𝔠 := zeroSetCondition D b Z) (P := (uS (OO W) D.K n).toLoc) _ trivial (FlaggedLoci.eps_mem (O := OO W) d.1 h))).trans (map_one _)
  refine .trans ?_ ((rel (.wt w d i _ (if_pos ⟨V, m.2⟩) k.1)).trans (ep _))
  rw [← eq, ← e, ← σ.u_eq]
  exact congrArg (fun x => q (algebraMap σ.Z σ.G x)) (nb.wild w d i)
end GenericPointSeparation

open GenericPointSeparation in
variable (𝔱 𝒪) in
theorem apart (y : IsBase A 𝔶) : ∀ᶠ S in high A, ∀ (C : Cut n) b (h : C.c + b + D.N ≤ n + 1) (ν : NumberedSplittingAlgebra (𝔱.fr n S)) 𝔰 (σ : EdgeLemmas.Site 𝒪 𝔰 ν), b + 2 * D.b ≤ C.k → Seed (C.c + b) 𝔶 S 𝔰 →
    ∃ 𝔮 : Ideal σ.G, 𝔮.IsPrime ∧ σ.I (C.c + b) {C.edge} ≤ 𝔮 ∧ ∀ (k : Type) [Field k] (q : σ.B →+* k), RingHom.ker q = 𝔮.comap σ.γ → Apart ν C h (q.comp σ.f) := by
  filter_upwards [jumps 𝔱 𝒪 y, same_of_contributes y, y.eventually_isUnobstructed.filter_mono high_le] with S jp same U C b h ν 𝔰 σ hb s
  have st : (zeroSetCondition D (C.c + b) {C.edge}).Std n (C.c + b) := ⟨fun _ _ _ => rfl, fun _ h => h.elim⟩
  obtain ⟨𝔮, pr, c⟩ : ∃ 𝔮 : Ideal σ.G, 𝔮.IsPrime ∧ 𝔮.comap σ.u = (zeroSetCondition D (C.c + b) {C.edge}).locus 𝔶 S := by
    obtain ⟨_, c⟩ := σ.regular s U st (by refine le_trans ?_ s.ge; exact ClearPoints.all_mono (fun _ _ _ => id) (fun _ _ => trivial) (fun _ _ => False.elim) (fun _ => False.elim) fun _ => trivial)
    exact ⟨_, (Ideal.Quotient.isDomain_iff_prime _).1 (RegularLocalRings.isDomain _), c⟩
  have le := (U.nice (U.at_of_std st)).ge.trans c.ge
  refine ⟨𝔮, pr, Ideal.map_le_of_le_comap (le_trans ?_ le), fun k _ q ker => ⟨?_, σ.disc.map q, fun I fam => ?_⟩⟩
  · exact ClearPoints.all_mono (fun _ _ _ => id) (fun _ => id) le_rfl subset_rfl fun _ => trivial
  · rw [← map_natCast q, ← RingHom.mem_ker, ker, Ideal.mem_comap, map_natCast, ← map_natCast σ.u]; exact c.ge ((U.p_mem (U.at_of_std st)).2 trivial)
  by_cases! one : ∀ a ∈ S.U, 𝔱.𝔫.IsUnitAt 𝔱.V.set a → ∏ i, GenericPointSeparation.chr σ i (S.torusElementOfFamily I a i) - 1 ∈ 𝔮; swap
  · obtain ⟨a, m, un, ne⟩ := one
    have key (t : Fin (n + 1) → S.H) (ne : ∏ i, GenericPointSeparation.chr σ i (t i) - 1 ∉ 𝔮) : IsUnit (∏ i, q (σ.f (Sh.lim _ (ν.y.st.δ i (t i)).1)) - 1) := by
      rwa [← map_prod, ← q.map_one, ← map_sub, isUnit_iff_ne_zero, Ne, ← RingHom.mem_ker, ker, Ideal.mem_comap, map_sub, map_one, map_prod]
    refine .inr ⟨⟨a, m, un, key _ fun z => ne ?_⟩, a, m, by rw [map_prod, map_prod]; exact key _ ne⟩
    rw [← Ideal.Quotient.eq, map_prod] at z ⊢
    exact .trans (Finset.prod_congr rfl fun i _ => (part_drop ((Ideal.Quotient.mk 𝔮).toMonoidHom.comp (GenericPointSeparation.chr σ i)) (P := (i ∈ I ·))
      (chr_block σ (q := Ideal.Quotient.mk 𝔮) (h := h) (fun _ m => Ideal.Quotient.eq_zero_iff_mem.2 (le m)) un i)).symm) z
  obtain ⟨J, tame, wild, -⟩ := same 𝔰 ⟨s.prime, by refine le_trans ?_ s.ge; exact ClearPoints.all_mono nofun (fun _ _ => trivial) (fun _ _ => False.elim) (fun _ => False.elim) fun _ => trivial, s.le⟩ I fam fun a m un => by
    have := le_maximalIdeal pr.ne_top (one a m fun v k => un v (place_mem_of_mem_set k))
    refine (Ideal.Quotient.mk_eq_one_iff_sub_mem _).2 (σ.centre.le (Ideal.mem_comap.2 ?_))
    simpa only [← residue_eq_zero_iff, map_sub, map_one, map_prod, chr_diag] using this
  have ju := jp ν _ 𝔰 σ J 𝔮 s fun a m d => by
    convert one a m fun v k => ⟨1, one_mem _, (map_one (S.locHom v.1.place)).trans
      ((ClearPoints.part_deep d fun u n => iff_of_false (fun (e : u = v) => n (e ▸ ClearPoints.wild_of_V (place_mem_of_mem_set k))) (Set.notMem_empty u)).trans (S.part_empty a)).symm⟩ using 2
    rw [← Fintype.prod_ite_mem]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [show S.torusElementOfFamily I a i = S.part {_v | i ∈ J} a from ClearPoints.part_deep d fun v n => by simp [tame v n]]
    by_cases m : i ∈ J <;> simp [m]
  obtain ⟨v, -⟩ := ClearPoints.exists_off (D := D) 1
  obtain ⟨r, pos, lt, e⟩ := fam
  obtain rfl : J.card = r := (wild ⟨v, v.2.mem S⟩ v.2).1.symm.trans (e _)
  have k := (EdgeLemmas.of_jumps (m := C.edge) (Finset.card_pos.1 pos) (fun e => by simp [e] at lt) fun j ne => not_not.1 fun k => ne ((U.t_mem (U.at_of_std st) j).1 (c.le (ju j k)))).2
  suffices ∀ v, I v = J from .inl ⟨decide (0 ∈ J), fun v i => by rw [this, k i, decide_eq_true_eq]⟩
  refine fun v => (em _).elim (fun w => ?_) (tame v)
  have free (i : Fin (n + 1)) (o : ¬ (C.c + b ≤ i.1 ∧ i.1 < C.c + b + D.N)) := s.free _ _ _ (wild v w) i (if_neg fun h => o h.2)
  by_contra ne
  obtain ⟨i, i₁, i₂⟩ := Finset.not_subset.1 fun l => ne (Finset.eq_of_subset_of_card_le l (wild v w).1.ge)
  obtain ⟨j, j₁, j₂⟩ := Finset.not_subset.1 fun l => ne (Finset.eq_of_subset_of_card_le l (wild v w).1.le).symm
  have hi := not_not.1 fun o => i₂ ((free i o).1 i₁)
  have hj := not_not.1 fun o => j₂ ((free j o).2 j₁)
  have cc := EdgeLemmas.cut_cases C
  have N : D.N = 2 * D.b + 1 := rfl
  exact i₂ ((k i).2 (.trans (by omega) ((k j).1 j₁)))

end ArcSiteLemmas

end ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas
