import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Families.CohomologyLines
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Families.PolynomialHeckeRing
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.FiniteTriangle
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Ribbons
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.Basic
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.ThetaValues
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.PurityFamilies
open CategoryTheory IsLocalRing Gal Function ArtinSoluble.CA
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W R B H : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {n b : ℕ} {S T : D.K.Lev} [CommRing R] [CommRing B] [CommRing H]
open Ex
open scoped Fr

section
open ArtinAllFields.Cx Ch Sh Sh.ExactFreeChains
theorem hecke_out {K : Type} [Field K] [NumberField K] {X : Side p K} {L v i} (lev : IsLev p L) (hv : v ∉ L) (o : i = 0 ∨ n < i) :
    (Oper.hecke X L v i : Oper n R X L) = if i = 0 then 1 else 0 := Oper.injective_operator_ch <| funext fun C => Sys.hom_ext fun s _ f m => by
  rw [Oper.ch_hecke_eq_hecke_sy lev hv]
  refine ((X.isMap_hecke lev hv C.supp i).map_of m).trans ?_
  rcases o with rfl | lt
  · rw [(heckeP_comm lev hv hv 0 0 m).2, if_pos rfl, map_one, List.map_id]; rfl
  · rw [show heckeP v i f = (0 : R) • f by ext; simp [heckeP, heckeT, lt.not_ge], List.map_id, ((Sys.isCo_of _).lin _).smul _ _ m, if_neg (by omega)]; simp
end

theorem ae_snd {P : ℕ → Prop} (h : ∀ᶠ m in ArtinSoluble.NatHyperfilter, P m) : ∀ᶠ i : StageIndex₂ in Pat.StageUltrafilter₃, P i.2 := (Filter.Eventually.of_forall fun _ => h : ∀ᶠ _ : ℕ in ArtinSoluble.NatHyperfilter, ∀ᶠ m in ArtinSoluble.NatHyperfilter, P m)

theorem exists_finite (𝔣 : Frame W n S) [IsDomain B] (ρ : OO 𝔣.Λ →+* B) (π : B →+* H) (g : 𝕋 (OO W) D.K n →+* H) (q : (RingHom.ker g).IsPrime)
    (fin : ((Ideal.Quotient.mk (RingHom.ker g)).comp 𝔣.ι).Finite) (kg : rel₀ _ n S ≤ RingHom.ker g) (comm : g.comp 𝔣.ι = π.comp ρ) (t : TamePrime D.K → ℕ → B)
    (ht : ∀ v : TamePrime D.K, v.1 ∉ S.primes → t v 0 = 1 ∧ (∀ i, n + 1 < i → t v i = 0) ∧ ∀ i, π (t v i) = g ((uT _ D.K n).rev v i))
    (s : Set B) (fg : letI := ρ.toAlgebra; ∃ N : Submodule (OO 𝔣.Λ) B, N.FG ∧ s ⊆ N) (one : 1 ∈ s) (mul : ∀ v i, ∀ x ∈ s, t v i * x ∈ s) :
    ∃ G : _ →+* B, G.comp 𝔣.ι = ρ ∧ π.comp G = g ∧ rel₀ _ n S ≤ RingHom.ker G ∧ (∀ v : TamePrime D.K, v.1 ∉ S.primes → ∀ i, G ((uT _ D.K n).rev v i) = t v i) ∧
      ((Ideal.Quotient.mk (RingHom.ker G)).comp 𝔣.ι).Finite := by
  have : IsNoetherianRing (OO 𝔣.Λ) := (Fr.isCNL_ultrapower 𝔣.Λ).isNoetherianRing
  let u : Set B := {x | ∃ v : TamePrime D.K, v.1 ∉ S.primes ∧ ∃ i, t v i = x}
  obtain ⟨C, _, a, j, fa, inj, rfl, mem, rg⟩ : ∃ (C : Type) (_ : CommRing C) (a : OO 𝔣.Λ →+* C) (j : C →+* B), a.Finite ∧ Injective j ∧ j.comp a = ρ ∧ u ⊆ Set.range j ∧
      ∀ c, π (j c) ∈ g.range := by
    let := ρ.toAlgebra
    obtain ⟨N, fg, le⟩ := fg
    refine ⟨Algebra.adjoin (OO 𝔣.Λ) u, inferInstance, algebraMap _ _, (Subalgebra.val _).toRingHom, RingHom.finite_algebraMap.2 (Module.Finite.iff_fg (N := (Algebra.adjoin (OO 𝔣.Λ) u).toSubmodule) |>.2 (fg.of_le ?_)),
      Subtype.val_injective, rfl, fun x m => ⟨⟨x, Algebra.subset_adjoin m⟩, rfl⟩, fun c => Algebra.adjoin_le (S := ⟨(g.range.comap π).toSubsemiring, fun a => ⟨_, RingHom.congr_fun comm a⟩⟩)
        (by rintro _ ⟨v, m, i, rfl⟩; exact ⟨_, ((ht v m).2.2 i).symm⟩) c.2⟩
    rw [Algebra.adjoin_eq_span, Submodule.span_le]
    exact fun x m => le (Submonoid.closure_induction_left one (by rintro _ ⟨v, -, i, rfl⟩ y -; exact mul v i y) m)
  have := inj.isDomain
  have := isCNL_of_finite_of_isDomain a fa
  have := isCNL_of_finite_of_isDomain _ fin
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk (RingHom.ker g)) Ideal.Quotient.mk_surjective
  obtain ⟨π', k⟩ : ∃ π' : C →+* _ ⧸ RingHom.ker g, ∀ {c r}, π' c = Ideal.Quotient.mk _ r ↔ π (j c) = g r :=
    ⟨g.quotientKerEquivRange.symm.toRingHom.comp ((π.comp j).codRestrict _ rg), g.quotientKerEquivRange.symm_apply_eq.trans Subtype.ext_iff⟩
  choose! t' e using fun v m i => mem ⟨v, m, i, rfl⟩
  obtain ⟨G, rfl, x, y, z⟩ := exists_lift 𝔣 a π' (Ideal.Quotient.mk _) (by rwa [Ideal.mk_ker]) (fun a => k.2 (RingHom.congr_fun comm a).symm) t' fun v m =>
    ⟨inj (by rw [e v m, (ht v m).1, map_one]), fun i l => inj (by rw [e v m, (ht v m).2.1 i l, map_zero]), fun i => k.2 (by rw [e v m, (ht v m).2.2])⟩
  refine ⟨j.comp G, rfl, RingHom.ext fun r => k.1 (RingHom.congr_fun x r), ?_⟩
  rw [G.ker_comp_of_injective inj]
  have f {A C E : Type} [CommRing A] [CommRing C] [CommRing E] [IsNoetherianRing A] (f : A →+* C) (g : C →+* E) (i : Injective g) (h : (g.comp f).Finite) : f.Finite := by
    algebraize [f, g, g.comp f]; exact Module.Finite.of_injective (IsScalarTower.toAlgHom A C E).toLinearMap i
  exact ⟨y, fun v m i => (congrArg j (z v m i)).trans (e v m i), f _ _ G.kerLift_injective fa⟩

section
variable {𝔣 : Frame W n S} {𝔫 : Sh.Num D.K} {τ : 𝔣.Tower 𝔫} {ρ : OO 𝔣.Λ →+* B} {Z : Set (𝔣.Ops 𝔫)} {X Y : 𝔣.Ops 𝔫} {j : ℤ} {e : 𝔣.Ops 𝔫 →₀ B} {val : 𝔣.Ops 𝔫 → B}

theorem op_congr (h : ∀ᶠ i in Pat.StageUltrafilter₃, X i = Y i) : (𝔣.cxR τ ρ).op X = (𝔣.cxR τ ρ).op Y :=
  NatTrans.congr_app (Sh.patchOp_congr 𝔫.X (𝔫.lev S) (ρ.comp (Sh.lim _)) _ ⊥ X Y ((Sh.factorsThroughGerm_of_isLim (Sh.isLim_lim 𝔣.Λ)).comp ρ) h) _

theorem op_htpy (h : ∀ᶠ i in Pat.StageUltrafilter₃, ((X - Y) i).Null) : ArtinAllFields.OperatorCalculus.Htpy ((𝔣.cxR τ ρ).op X) ((𝔣.cxR τ ρ).op Y) :=
  Sh.patchOp_htpy 𝔫.X (𝔫.lev S) (ρ.comp (Sh.lim _)) _ ⊥ X Y ((Sh.factorsThroughGerm_of_isLim (Sh.isLim_lim 𝔣.Λ)).comp ρ) h _

theorem hecke_ae {v i} (m : v ∉ S.primes) (o : i = 0 ∨ n + 1 < i) : ∀ᶠ k in Pat.StageUltrafilter₃, 𝔫.hecke _ S _ v i k = (if i = 0 then 1 else 0 : 𝔣.Ops 𝔫) k :=
  (ae_snd (𝔫.mem_lev S v)).mono fun k h => (hecke_out (𝔫.isLev S _) (mt h.1 m) o).trans (by split_ifs <;> rfl)

seal Sh.Num.cx Sh.Num.op Sh.Num.sharp Sh.Num.blkWild Sh.Num.ordWild

theorem complexWithOperators_comp_eq (g : _ →+* B) : 𝔣.cxR τ (g.comp 𝔣.ι) = ⟨𝔣.cx τ g, 𝔣.op τ g⟩ := by delta Frame.cxR Frame.op Frame.cx Frame.x; rw [RingHom.comp_assoc]

theorem has_iff {g} : 𝔣.Has τ g val ↔ 𝔣.Eigen g val ∧ ∃ c : Vec (𝔣.cxR τ (g.comp 𝔣.ι)).X (Sh.top (n + 1) 𝔫.K), ∀ T, c.val (OrdinaryComplexParts.op _ T) = val T := by rw [complexWithOperators_comp_eq]; rfl

theorem on_iff {g} : 𝔣.CutsOutRankOneEigenmodule τ g e val ↔ 𝔣.Eigen g val ∧ ∃ c : Vec (𝔣.cxR τ (g.comp 𝔣.ι)).X (Sh.top (n + 1) 𝔫.K), c.IsProj (OrdinaryComplexParts.act _ e) ∧ ∀ T, c.val (OrdinaryComplexParts.op _ T) = val T := by
  rw [complexWithOperators_comp_eq]; rfl

theorem perf (dp : S.IsDeep) {u} (h : 𝔫.IsFin 𝔣.y.st u τ) (ρ : _ →+* B) : Sh.Perf (p : B) (𝔣.cxR τ ρ).X :=
  h.perf (x := ρ.comp (Sh.lim _)) (InductionComplexes.frame_datum_valid_of_isDeep 𝔣 dp) ((Sh.factorsThroughGerm_of_isLim (Sh.isLim_lim 𝔣.Λ)).comp ρ) (.inl rfl)

seal Frame.cxR

variable (τ ρ j) in
def rep : 𝔣.Ops 𝔫 →+* Module.End B ((𝔣.cxR τ ρ).X.homology j) := (Sh.OperatorProjectors.hAlg j _).toRingHom.comp (𝔣.exists_ringHom_cxR_op τ ρ).choose

theorem homologyMap_op_eq_rep : hm j ((𝔣.cxR τ ρ).op X) = rep τ ρ j X := congrArg (hm j) (congrFun (𝔣.exists_ringHom_cxR_op τ ρ).choose_spec X).symm

attribute [irreducible] rep

theorem rep_mul (z) : rep τ ρ j (X * Y) z = rep τ ρ j X (rep τ ρ j Y z) := by rw [RingHom.map_mul, Module.End.mul_apply]
theorem rep_one (z) : rep τ ρ j 1 z = z := by rw [RingHom.map_one, Module.End.one_apply]

theorem act_comm (hZ : ∀ T ∈ Z, 𝔣.IsLetter T) (supp : ∀ T ∈ e.support, T ∈ 𝔣.polys Z) (v i z) :
    hm j ((𝔣.cxR τ ρ).act e) (rep τ ρ j (𝔫.hecke _ S _ v i) z) = rep τ ρ j (𝔫.hecke _ S _ v i) (hm j ((𝔣.cxR τ ρ).act e) z) := by
  suffices Commute (hm j ((𝔣.cxR τ ρ).act e)) (rep τ ρ j (𝔫.hecke _ S _ v i)) by simpa only [Module.End.mul_apply] using LinearMap.congr_fun this.eq z
  rw [homologyMap_act]
  refine .sum_left _ _ _ fun T m => .smul_left ?_ _
  replace m := supp T m
  rw [homologyMap_op_eq_rep]
  induction m using Subring.closure_induction with
  | zero => rw [RingHom.map_zero]; exact .zero_left _
  | add _ _ _ _ a b => rw [RingHom.map_add]; exact a.add_left b
  | neg _ _ a => rw [RingHom.map_neg]; exact a.neg_left
  | one => rw [RingHom.map_one]; exact .one_left _
  | mul _ _ _ _ a b => rw [RingHom.map_mul]; exact a.mul_left b
  | mem T m =>
    rw [commute_iff_eq, ← RingHom.map_mul, ← RingHom.map_mul]
    obtain m | ⟨u, k, rfl⟩ | ⟨a, rfl⟩ := m
    · rw [← homologyMap_op_eq_rep, ← homologyMap_op_eq_rep, homologyMap_eq_of_homotopy₃ (op_htpy ((hZ T m).comm v i))]
    · exact congrArg _ (funext fun _ => Sh.ExactFreeChains.hecke_comm (𝔫.isLev S _) ..)
    · exact congrArg _ (funext fun k => (Commute.one_left (𝔫.hecke (n + 1) S (Sh.TruncatedStageRing 𝔣.Λ) v i k)).smul_left (a k))

theorem exists_eigen (hZ : ∀ T ∈ Z, 𝔣.IsLetter T) (supp : ∀ T ∈ e.support, T ∈ 𝔣.polys Z) (h : ∃ c : Vec (𝔣.cxR τ ρ).X j, c.IsProj (OrdinaryComplexParts.act _ e) ∧ ∀ T, c.val (OrdinaryComplexParts.op _ T) = val T) :
    ∃ (x : _) (l : _ →ₗ[B] B), l x = 1 ∧ (∀ T, l (rep τ ρ j T x) = val T) ∧ (∀ v i, rep τ ρ j (𝔫.hecke _ S _ v i) x = val (𝔫.hecke _ S _ v i) • x) ∧
      ∀ v i z, l (rep τ ρ j (𝔫.hecke _ S _ v i) z) = val (𝔫.hecke _ S _ v i) * l z := by
  obtain ⟨c, pr, hv⟩ := h
  obtain ⟨x, l, one, k, P⟩ := of_vec c
  simp only [← k, homologyMap_op_eq_rep] at hv
  have c := act_comm (τ := τ) (ρ := ρ) (j := j) hZ supp
  simp only [(P _ pr).1] at c
  exact ⟨x, l, one, hv, fun v i => by rw [← hv, c, one, one_smul], fun v i z => by simpa only [LinearMap.map_smul, one, hv, smul_eq_mul, mul_one, mul_comm (l z)] using congrArg l (c v i z)⟩

theorem exists_point [IsDomain B] {J : Ideal _} (dp : S.IsDeep) (hZ : ∀ T ∈ Z, 𝔣.IsLetter T) (pr : J.IsPrime) (fi : ((Ideal.Quotient.mk J).comp 𝔣.ι).Finite) (rl : rel₀ _ n S ≤ J)
    (fin : ∃ c, 𝔫.IsFin 𝔣.y.st (p ^ c) τ) (up : IsUnit (p : B)) {π : B →+* H} {g : _ →+* H} (kg : RingHom.ker g = J)
    (comm : g.comp 𝔣.ι = π.comp ρ) (supp : ∀ T ∈ e.support, T ∈ 𝔣.polys Z)
    (crit : ∃ c : Vec (𝔣.cxR τ ρ).X (Sh.top (n + 1) 𝔫.K), c.IsProj (OrdinaryComplexParts.act _ e) ∧ ∀ T, c.val (OrdinaryComplexParts.op _ T) = val T)
    (eig : ∀ v : TamePrime D.K, v.1 ∉ S.primes → ∀ i, π (val (𝔫.hecke _ S _ v.1 i)) = g ((uT _ D.K n).rev v i)) :
    ∃ G : _ →+* B, G.comp 𝔣.ι = ρ ∧ π.comp G = g ∧ rel₀ _ n S ≤ RingHom.ker G ∧ 𝔣.CutsOutRankOneEigenmodule τ G e val ∧ ((Ideal.Quotient.mk (RingHom.ker G)).comp 𝔣.ι).Finite := by
  obtain ⟨x, l, one, hv, ex, el⟩ := exists_eigen hZ supp crit
  have mul (v i T) : val (T * 𝔫.hecke _ S _ v i) = val (𝔫.hecke _ S _ v i) * val T ∧ val (𝔫.hecke _ S _ v i * T) = val (𝔫.hecke _ S _ v i) * val T :=
    ⟨by rw [← hv, rep_mul, ex, LinearMap.map_smul, l.map_smul, hv, smul_eq_mul], by rw [← hv, rep_mul, el, hv]⟩
  have v1 : val 1 = 1 := by rw [← hv, rep_one, one]
  have out {v i} (m : v ∉ S.primes) (o : i = 0 ∨ n + 1 < i) : val (𝔫.hecke _ S _ v i) = val (if i = 0 then 1 else 0) := by rw [← hv, ← homologyMap_op_eq_rep, op_congr (hecke_ae m o), homologyMap_op_eq_rep, hv]
  obtain ⟨N, fg, mem⟩ : letI := ρ.toAlgebra; ∃ N : Submodule (OO 𝔣.Λ) B, N.FG ∧ ∀ T, val T ∈ N := by
    obtain ⟨c, -, e⟩ := crit
    have q := (𝔣.cxR_baseChange τ (.id _) ρ).symm
    rw [ρ.comp_id] at q
    obtain ⟨c, k⟩ := vec_eqv q c
    obtain ⟨r, b⟩ := perf dp fin.choose_spec (RingHom.id _)
    exact (exists_fg b (by rwa [map_natCast]) c).imp fun N h => ⟨h.1, fun T => by rw [← e, ← k]; exact h.2 _⟩
  subst kg
  obtain ⟨G, rfl, a, b, c, d⟩ := exists_finite 𝔣 ρ π g pr fi rl comm (fun v i => val (𝔫.hecke _ S _ v.1 i))
    (fun v m => ⟨by rw [out m (.inl rfl), if_pos rfl, v1], fun i lt => by rw [out m (.inr lt), if_neg (by omega), ← hv, RingHom.map_zero]; exact l.map_zero, eig v m⟩)
    (Set.range val) ⟨N, fg, Set.range_subset_iff.2 mem⟩ ⟨1, v1⟩ fun v i => Set.forall_mem_range.2 fun T => ⟨_, (mul v i T).1⟩
  exact ⟨G, rfl, a, b, on_iff.2 ⟨fun v m i T => by rw [c v m]; exact mul v i T, crit⟩, d⟩
end

theorem exists_artin [IsDomain B] [IsNoetherianRing B] {w : B} (pr : Prime w) (m : ℕ) : ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (f : B →+* R), IsArtinianRing R ∧
    (∀ x, f x = 0 ↔ w ^ (m + 1) ∣ x) ∧ (maximalIdeal R).comap f = .span {w} := by
  have q := (Ideal.span_singleton_prime pr.1).2 pr
  have k (x) : x ∈ sat (.span {w ^ (m + 1)}) (.span {w}) ↔ w ^ (m + 1) ∣ x := by
    simp only [mem_sat q, Ideal.mem_span_singleton]; exact ⟨fun ⟨u, a, b⟩ => pr.pow_dvd_of_dvd_mul_left _ a b, fun h => ⟨1, pr.not_dvd_one, h.mul_left 1⟩⟩
  obtain ⟨R, _, _, _, f, g⟩ : ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (_ : IsNoetherianRing R) (f : B →+* R), LocalRingUniversalProperty.IsGerm (.span {w ^ (m + 1)}) (.span {w}) f := by
    have g := LocalRingUniversalProperty.germ_bot q
    have := Ideal.Quotient.nontrivial_iff.2 fun e => pr.not_dvd_one ((dvd_pow_self w m.succ_ne_zero).trans ((k 1).1 ((g.mem_map bot_le).1 (e.ge trivial))))
    exact ⟨_, _, .of_surjective' _ Ideal.Quotient.mk_surjective, inferInstance, _, g.quot bot_le⟩
  refine ⟨R, _, ‹_›, f, (isArtinianRing_iff_isNilpotent_maximalIdeal R).2 ⟨m + 1, ?_⟩, fun x => g.ker.trans (k x), Ideal.ext fun x => not_iff_comm.1 g.unit.symm⟩
  rw [← g.max, ← Ideal.map_pow, Ideal.span_singleton_pow]; exact (Ideal.map_eq_bot_iff_le_ker f).2 fun _ => g.zero

theorem noeth_of_le {𝔣 : Frame W n S} {I J} (fin : ((Ideal.Quotient.mk I).comp 𝔣.ι).Finite) (l : I ≤ J) : IsNoetherianRing (_ ⧸ J) := by
  have k {A C : Type} [CommRing A] [CommRing C] (_ : IsCNL A) (f : A →+* C) (h : f.Finite) : IsNoetherianRing C := by algebraize [f]; exact .of_finite A C
  exact k (Fr.isCNL_ultrapower 𝔣.Λ) _ ((RingHom.Finite.of_surjective _ (Ideal.Quotient.factor_surjective l)).comp fin)

theorem family_dvd (𝔱 : ComplexChoices W D) [IsDomain B] [IsNoetherianRing B] [IsDomain H] {G : 𝕋 (OO W) D.K n →+* B} {π : B →+* H} (su : Surjective π) (w : G (uT _ _ n).w ≠ 0)
    (ker : RingHom.ker π = .span {G (uT _ _ n).w}) (rl : rel₀ _ n S ⊔ relWt _ n (blk D b) ≤ RingHom.ker G) (fin : ((Ideal.Quotient.mk (RingHom.ker G)).comp (𝔱.fr n S).ι).Finite)
    {val} (crit : (𝔱.fr n S).Has (𝔱.crit n b S) G val) (ord : (𝔱.fr n S).Has ((𝔱.fr n S).ord 𝔱.𝔫) (π.comp G) (π ∘ val)) (m) :
    ∀ r ∈ 𝔱.family n b S (RingHom.ker (π.comp G)) m, G (uT _ _ n).w ^ m ∣ G r := fun r h => by
  rcases m with _ | m; simp
  obtain ⟨R, _, _, f, art, z, mx⟩ := exists_artin ((Ideal.span_singleton_prime w).1 (ker ▸ RingHom.ker_isPrime π)) m
  obtain ⟨s, e⟩ : ∃ s : H →+* _, ∀ x, s (π x) = residue R (f x) :=
    ⟨π.liftOfSurjective su ⟨(residue R).comp f, by rw [← RingHom.comap_ker, ker_residue, mx, ker]⟩, fun _ => RingHom.liftOfRightInverse_comp_apply ..⟩
  have le : RingHom.ker G ≤ RingHom.ker (f.comp G) := fun _ e => (congrArg f e).trans f.map_zero
  have := noeth_of_le fin le
  have o := ord.map s
  rw [show s.comp (π.comp G) = (residue R).comp (f.comp G) from RingHom.ext fun _ => e _, show s ∘ π ∘ val = residue R ∘ f ∘ val from funext fun _ => e _] at o
  simp only [ComplexChoices.family, Ideal.mem_iInf] at h
  exact (z _).1 (h R _ _ (f.comp G) ⟨art, rl.trans le, _, crit.map f, o⟩ (isNoetherianRing_of_ringEquiv _ (f.comp G).quotientKerEquivRange)
    (by rw [← Ideal.comap_comap, mx, ← ker]; rfl) ((f.map_pow ..).symm.trans ((z _).2 dvd_rfl)))

theorem ι_w (𝔣 : Frame W n S) : 𝔣.ι 𝔣.wInLimitRing = (uT _ _ n).w := (𝔣.ι_X _).trans (congrArg _ 𝔣.var_w)

theorem rel_sup_relWt_le {𝔣 : Frame W n S} {I 𝔠} (l : rel₀ _ n S ≤ I) (w : 𝔣.weightIdeal₂ 𝔠 ≤ I.comap 𝔣.ι) : rel₀ _ n S ⊔ relWt _ n 𝔠 ≤ I := sup_le l <| Ideal.span_le.2 fun r m => by
  obtain ⟨a, k⟩ : ∃ a, 𝔣.ι a - r ∈ rel₀ _ n S := by
    obtain ⟨v, g, i, h, -, -, rfl⟩ := m
    obtain ⟨e, he⟩ := 𝔣.exists_equiv
    refine ⟨𝔣.δR v g i - e.symm (epow (OO W) g.1 h), ?_⟩
    rw [map_sub, he (e.symm _), e.apply_symm_apply, epow, epow, AlgHom.commutes, sub_sub_sub_cancel_right]; exact 𝔣.δ v g i
  exact (I.sub_mem_iff_right (w (Ideal.mem_comap.2 ((Submodule.sub_mem_iff_left _ (Ideal.mem_sup_right (Ideal.subset_span m))).1 (Ideal.mem_sup_left k))))).1 (l k)

end ArtinAllFields.EF.RankInduction₂.Purity₃.PurityFamilies
