import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Centre.Chart
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Chart
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Patching
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical ArtinAllFields.Cx.Lc
namespace ArtinAllFields.EF.Sh
open CategoryTheory _root_.ArtinAllFields.Cx _root_.ArtinAllFields.Cx.Lc Function CentralScalarChains
open ArtinSoluble (NatHyperfilter)
variable {p N : ℕ} [Fact p.Prime]

namespace CentralScalarChains
variable {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] (X : Side p K)

def grp (V : RepCochainComplex R (GA K N)) (t : R) (I : Ideal R) (χ : (Af K)ˣ →* Rˣ) : Subgroup (Af K)ˣ where
  carrier := {z | ∃ c : Rˣ, Units.map (Ideal.Quotient.mk I).toMonoidHom c = Units.map (Ideal.Quotient.mk I).toMonoidHom (χ z) ∧
    Acts V t (c * eps p .univ R z ^ N.choose 2 : Rˣ) (ctr N X z)}
  one_mem' := ⟨1, by simp, .strict (by simp)⟩
  mul_mem' := fun ⟨c, e, a⟩ ⟨c', e', a'⟩ => ⟨c * c', by simp only [map_mul, e, e'], by
    rw [map_mul, map_mul, mul_pow, mul_mul_mul_comm]; exact a.mul (ctr_mul_comm _) a'⟩
  inv_mem' := fun ⟨c, e, a⟩ => ⟨c⁻¹, by simp only [map_inv, e], by rw [map_inv, map_inv, inv_pow, ← mul_inv]; exact a.inv (ctr_mul_comm _)⟩

theorem split {v : Pl K} {ϖ : (Af K)ˣ} (a : part {v} ϖ = ϖ) (h : IsSUnit ∅ (ϖ / unif v)) (z : (Af K)ˣ) :
    ∃ (n : ℤ) (u : _), IsSUnit ∅ u ∧ part {v} z = ϖ ^ n * part {v} u := by
  refine ⟨-FixedFieldPlaces.lg v z, ϖ ^ FixedFieldPlaces.lg v z * part {v} z, ?_, by simp [a, part_part]⟩
  simp only [FixedFieldPlaces.sunit_iff, FixedFieldPlaces.logValuation_div, sub_eq_zero] at h ⊢
  intro w m
  rw [FixedFieldPlaces.logValuation_mul₃, FixedFieldPlaces.logValuation_zpow₂, h w m, FixedFieldPlaces.lg_part_eq_ite, FixedFieldPlaces.logValuation_uniformizer]
  by_cases e : w = v <;> simp [e]

theorem tame_mem {g : Gen K} (h : g.Valid p) {H : Subgroup (Af K)ˣ} (k : ℕ) (ϖ : g.ϖ ∈ H) (τ : g.τ ∈ H) (o : ∀ u, IsSUnit ∅ u → part {g.w} u ^ p ^ k ∈ H) (z) :
    part {g.w} z ∈ H := by
  simp only [← QuotientGroup.eq_one_iff] at *
  refine FixedFieldPlaces.kills_part z h (ψ := QuotientGroup.mk' H) (k := k) (fun a => ?_) ϖ τ
  obtain ⟨n, u, hu, e⟩ := split h.ϖ_at h.ϖ_unif a
  simpa [e, ϖ] using o u hu

include X

theorem eps_deep {v : Pl K} (t : v ∉ wild p K) (n : (Ideal.absNorm v.asIdeal : R) = 1) (z : (Af K)ˣ) : eps p .univ R (part {v} z) = 1 := by
  obtain ⟨k, u, hu, e⟩ := split (part_unif (T := {v}) rfl) (by simp [IsSUnit]) z
  have a := eps_unif (R := R) (T := .univ) t trivial X.totallyComplex
  have b := eps_unit (p := p) (R := R) (T := .univ) (T' := {v}ᶜ) (x := u) (by simpa) (fun w _ => hu w id) X.totallyComplex
  rw [n, mul_one, Units.val_eq_one] at a
  simpa [e, a] using b

theorem top_eps {S q e} {u : Kˣ} (lev : IsLev p S) (hq : q ∉ S) (un : IsSUnit S (unif q ^ (e : ℕ) * princ u)) :
    (topCoefficient N q : R) ^ e * (eps p .univ R (part S (princ u)) : R) ^ N.choose 2 = ((-1) ^ N) ^ e := by
  have a := eps_unif (R := R) (T := .univ) (fun m => hq (lev.wild m)) trivial X.totallyComplex
  have b := eps_unit (R := R) (T := .univ) S lev.wild un X.totallyComplex
  have c : eps p .univ R (part S (princ u)) * eps p .univ R (part Sᶜ (princ u)) = 1 := by
    simpa [eps] using eps_princ (p := p) (T := S) (R := R) u X.totallyComplex
  rw [map_mul, map_mul, ← c, mul_left_inj, map_pow, map_pow, part_unif (T := Sᶜ) hq] at b
  have := congrArg (fun x : R => ((-1) ^ N * x ^ N.choose 2) ^ e) a
  simp only [one_pow, mul_one] at this
  rw [← b, ← this, topCoefficient]; push_cast; ring

end CentralScalarChains

namespace Num
variable {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev}

def clNo : ℕ := (GlobalReciprocity.PrincipalSupSUnits (K := D.K) ∅).index

theorem clNo_ne : D.clNo ≠ 0 := (FixedFieldPlaces.back D (fun L _ _ => (GlobalReciprocity.PrincipalSupSUnits (K := L) ∅).FiniteIndex) (.of_forall fun m => (GlobalReciprocity.isRec F m).finite _)).1

theorem exists_generators (b : ℕ → (Af D.K)ˣ) {h} (e : D.limCl S b = S.art h) (k : ℕ) : ∃ u : ℕ → D.Kˣ,
    (∀ᶠ m in NatHyperfilter, IsSUnit (D.lev S m) (b m ^ D.clNo * princ (u m))) ∧ ∃ y, y ^ p ^ k = D.lim S (b ^ D.clNo * fun m => princ (u m)) / h ^ D.clNo := by
  obtain ⟨a, ha, rfl⟩ : ∃ a, (∀ m, IsSUnit (D.lev S m) (a m)) ∧ D.lim S a = h := by
    obtain ⟨a, rfl⟩ := D.lim_surjective S h
    exact ⟨fun m => part (D.lev S m) (a m), fun m v n => by rw [valuation_part, if_neg n], FixedFieldPlaces.lim_congr D S (.of_forall fun m => by simp [part_part])⟩
  have := (S.recCl_pow k _).1 ⟨1, .trans (by rw [map_div, e, (D.isLimCl S).unram a (.of_forall ha)]; simp) (D.limCl_eq S (b / a))⟩
  have key {L : Type} [Field L] [NumberField L] {f f'} {g : Pl D.K → Pl L} (s : FixedFieldPlaces.Same f f' g) (T x)
      (h : ∃ (y u : (Af L)ˣ) (c : Lˣ), IsSUnit (g '' T) u ∧ f x = y ^ p ^ k * princ c * part (g '' T)ᶜ u) :
      ∃ c : D.Kˣ, x ^ D.clNo * princ c ∈ GlobalReciprocity.SU T ∧ ∃ y, y ^ p ^ k = part T (x ^ D.clNo * princ c) := by
    cases s
    simp only [Set.image_id, MonoidHom.id_apply] at h
    obtain ⟨y, u, c, hu, e⟩ := h
    obtain ⟨d, hd⟩ := GlobalReciprocity.exists_div_princ_mem_sUnits (x := y ^ D.clNo) (Subgroup.pow_index_mem _ y)
    have : x ^ D.clNo * princ (c ^ D.clNo * d ^ p ^ k)⁻¹ = (y ^ D.clNo / princ d) ^ p ^ k * part Tᶜ u ^ D.clNo := Additive.ofMul.injective <| by
      simp only [e, map_inv, map_mul, map_pow, ofMul_mul, ofMul_inv, ofMul_pow, ofMul_div]; module
    use (c ^ D.clNo * d ^ p ^ k)⁻¹
    rw [this]
    exact ⟨mul_mem (Subgroup.pow_mem _ (by exact fun v _ => hd v id) _) (Subgroup.pow_mem _ (by intro v n; simp [valuation_part, hu v n]) _),
      part T (y ^ D.clNo / princ d), by simp [part_part]⟩
  obtain ⟨u, hu⟩ := ((this.and ((FixedFieldPlaces.ae_same D).and (FixedFieldPlaces.placeToStage_lev D S))).mono fun m h => key h.2.1 (D.lev S m) ((b / a) m) (by rw [h.2.2]; exact h.1)).choice
  simp only [Pi.div_apply, div_pow, div_mul_eq_mul_div] at hu
  refine ⟨u, hu.mono fun m h => ?_, by rw [← map_pow, ← map_div]; exact (FixedFieldPlaces.lim_pow D S k _).2 (hu.mono fun _ h => h.2)⟩
  have := mul_mem h.1 ((GlobalReciprocity.SU _).pow_mem (ha m) D.clNo)
  rwa [div_mul_cancel] at this

variable {Λ A : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [Algebra ℤ_[p] Λ] [CommRing A]

abbrev atSt (Ω : S.H →* Λˣ) (j : ℕ) : S.H →* (TruncatedStageRing Λ j)ˣ := (Units.map (algebraMap Λ (TruncatedStageRing Λ j)).toMonoidHom).comp Ω

structure WildCentre (τ : Tower N D.K (TruncatedStageRing Λ)) (t : ℕ) (I : Ideal Λ) (Ω : S.H →* Λˣ) : Prop where
  off : ∀ i z, part (wild p D.K) z = 1 → ∀ n x, ((τ i).X n).ρ (sca N z) x = x
  mem : ∀ i, ∀ v ∈ wild p D.K, ∀ z, part {v} z ∈ grp D.X (τ i) t (I.map (algebraMap _ _)) ((atSt Ω i.1).comp (D.toH S))

structure TameCentre (y : Datum (N + 1) Λ S) (Ω : S.H →* Λˣ) : Prop where
  small : ∀ h, ¬ IsUnit ((Ω h : Λ) - 1)
  φ : ∀ v : Tame S, Ω v.φ = y.s v (.last N)
  τ : ∀ v : Tame S, IsNorm (y.poly v) (y.s v) (Ω v.τ)

variable {D} {y : Datum (N + 1) Λ S} {τ : Tower (N + 1) D.K (TruncatedStageRing Λ)} {t : ℕ} {I : Ideal Λ} {Ω : S.H →* Λˣ}

theorem sharp_centre (W : D.WildCentre τ t I Ω) (T : TameCentre y Ω) {i : StageIndex₂} (st : IsSt p (TruncatedStageRing Λ i.1)) {χ J} (c : D.IsChr (atSt Ω i.1) i.2 χ)
    (h : IsChart p (fun v : Tame S => D.gen v i.2) (y.st.at_ i).poly J) (z) :
    part (D.lev S i.2) z ∈ grp D.X ((D.sharp y.st).obj τ i) t (I.map (algebraMap _ _)) χ := by
  rw [← FixedFieldPlaces.prod_part z (D.isLev S _).finite]
  refine prod_mem fun v m => ?_
  by_cases w : v ∈ wild p D.K
  · obtain ⟨a, e, k⟩ := W.mem i v w z
    refine ⟨a, ?_, k.tensor (D.symMod y.st i) _ ?_ (D.symAt_comm y.st i)⟩
    · rw [e, MonoidHom.comp_apply, ← c.wild, part_part, Set.inter_eq_right.2 (by simpa)]
    · rw [ctr_eq_sca_mix]
      exact chart_triv fun j => by simp [show (D.gen j.1.1 i.2).w ≠ v from fun e => (h.valid j).tame (e ▸ w)]
  obtain ⟨v, rfl⟩ := (D.lev_diff S i.2).le ⟨(Set.Finite.mem_toFinset _).1 m, w⟩
  have va := h.valid v
  have key (z) (e : part {(D.gen v i.2).w} z = z) (k : IsPoly (χ z).1 (sca (N + 1) z)
      (fun a : Tame S × Fin (N + 1) => chartT p _ (fun v : Tame S => D.gen v i.2) (y.st.at_ i).poly a.1 a.2) fun a => y.st.s a.1 a.2 i) :
      z ∈ grp D.X ((D.sharp y.st).obj τ i) t (I.map (algebraMap _ _)) χ := by
    refine ⟨_, rfl, ?_⟩
    rw [← e, eps_deep D.X w (norm_one h v), ctr_part_eq_sca_of_not_wild (by simpa), e, one_pow, mul_one]
    refine IsPoly.tensor (U := D.symMod y.st i) ?_ (W.off i z ?_) (D.symAt_comm y.st i)
    · rwa [symMod, commOr, if_pos fun _ _ => h.comm D.X.odd ..]
    · rw [← e, part_part, Set.inter_singleton_eq_empty.2 w, part_empty]
  obtain ⟨k, o⟩ := c.order
  refine tame_mem va (k + depth p (D.gen v i.2).w) (key _ va.ϖ_at ?_) (key _ va.τ_at ?_) (fun u hu => key _ (by simp [part_part]) ⟨1, ?_, fun x => ?_⟩) z
  · rw [c.ϖ, show (atSt Ω i.1 v.φ).1 = _ from congrArg (algebraMap Λ (TruncatedStageRing Λ i.1)) (T.φ v)]
    exact poly_ϖ (fun a => y.st.s a.1 a.2 i) (h.chartT_mk D.X.odd v) (.last N) rfl
  · refine poly_τ h _ (h.chartT_mk D.X.odd v) ?_
    rw [c.τ, show (y.st.at_ i).poly v = (y.poly v).map (algebraMap _ _) by simp [Datum.poly, Polynomial.map_sum, Datum.map]]
    exact (T.τ v).map _
  · rw [map_one, map_pow, pow_add, pow_mul, ← MonoidHom.pow_apply χ, o]; simp
  · rw [map_one, chart_triv fun j => ?_]; rfl
    obtain rfl | e := eq_or_ne j v
    · refine ⟨evU _ u ^ p ^ k, Subgroup.pow_mem _ ?_ _, by simp [pow_add, pow_mul]⟩
      exact le_antisymm (Valued.toNormedField.norm_le_one_iff.2 (hu _ id).le) (Valued.toNormedField.one_le_norm_iff.2 (hu _ id).ge)
    · simp [h.inj.ne e]

omit [Algebra ℤ_[p] Λ] in
theorem kills (x : StageRingProduct (TruncatedStageRing Λ) →+* A) (k : ∀ r ∈ I, x (algebraMap _ _ r) = 0) {a : StageRingProduct (TruncatedStageRing Λ)} (m : ∀ i, a i ∈ I.map (algebraMap Λ (TruncatedStageRing Λ i.1))) : x a = 0 := by
  obtain ⟨n, s, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian I)
  simp only [Ideal.submodule_span_eq, Ideal.map_span, ← Set.range_comp, Ideal.mem_span_range_iff_exists_fun] at m
  choose c e using m
  rw [show a = ∑ j, (fun i => c i j) * algebraMap Λ (StageRingProduct (TruncatedStageRing Λ)) (s j) from funext fun i => by simp [← e], map_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [map_mul, k _ (Submodule.subset_span ⟨j, rfl⟩), mul_zero]

theorem centre (ok : y.st.Ok) (W : D.WildCentre τ t I Ω) (T : TameCentre y Ω) {x : StageRingProduct (TruncatedStageRing Λ) →+* A} (ae : FactorsThroughGerm x) (k : ∀ r ∈ I, x (algebraMap _ _ r) = 0)
    {𝒜 : ℕ → Set (Pos D.K)} (s : ∀ m, D.X.IsSupp (D.lev S m) (𝒜 m)) {q} (hq : q ∉ S.primes) {h} {e : ℕ} (cl : S.art h = S.toCl (Gal.frob q) ^ e) :
    ArtinAllFields.OperatorCalculus.Htpy ((t : A) • (D.op x 𝒜 (D.hecke (N + 1) S _ q (N + 1) ^ (e * D.clNo))).app ((D.sharp y.st).obj τ))
      ((t * (((-1) ^ (N + 1)) ^ (e * D.clNo) * x (algebraMap Λ _ (Ω h)) ^ D.clNo) : A) • 𝟙 _) := by
  let P (i : StageIndex₂) (c : TruncatedStageRing Λ i.1) : Prop := ArtinAllFields.OperatorCalculus.Htpy ((t : TruncatedStageRing Λ i.1) • (totMap ((Oper.hecke D.X (D.lev S i.2) (D.pl q i.2) (N + 1) ^ (e * D.clNo)).nat
    (idRel (N + 1) (TruncatedStageRing Λ i.1) (D.lev S i.2)) (𝒜 i.2))).app ((D.sharp y.st).obj τ i)) ((t * (((-1) ^ (N + 1)) ^ (e * D.clNo) * c) : TruncatedStageRing Λ i.1) • 𝟙 _)
  have key : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∃ c : I.map (algebraMap Λ (TruncatedStageRing Λ i.1)), P i (c + algebraMap Λ _ (Ω h) ^ D.clNo) := by
    refine (D.isChart ok).mp (Filter.eventually_bind.2 (.of_forall fun j => Filter.eventually_map.2 ?_))
    obtain ⟨n, o⟩ := FixedFieldPlaces.exists_exponent (ok.ring j)
    replace o (h) : atSt Ω j h ^ p ^ n = 1 := Units.ext <| o _ ⟨j + 1,
      Ideal.Quotient.eq_zero_iff_mem.2 ((IsLocalRing.maximalIdeal Λ).pow_mem_pow (T.small h) (j + 1))⟩
    have fr := (D.isLimCl S).frob q.place (by rwa [← Fld.Lev.mem_primes]) _ (FixedFieldPlaces.isFrob_frob q)
    rw [F.prime_place] at fr
    obtain ⟨u, hu, z, ez⟩ := D.exists_generators (S := S) ((fun m => unif (D.pl q m)) ^ e) (h := h) (by rw [map_pow, fr, cl]) n
    have l : D.lim S (fun m => unif (D.pl q m)) = D.lim S 1 := FixedFieldPlaces.lim_congr D S <| (D.mem_lev S q).mono fun m a => by
      rw [unif, part_part, Set.inter_singleton_eq_empty.2 (mt a.1 hq)]; simp
    replace ez := congrArg (atSt Ω j) ez.symm
    simp only [map_mul, map_pow, l, map_one, one_pow, one_mul, o, map_div, div_eq_one] at ez
    filter_upwards [hu, D.mem_lev S q, FixedFieldPlaces.chr_spec D S (Λ := TruncatedStageRing Λ j) n fun m => princ (u m)] with m hu mq ch C
    obtain ⟨c, ec, a⟩ := sharp_centre W T (i := (j, m)) (ok.ring j) (ch _ o).1 C (princ (u m))
    rw [(ch _ o).1.at_, (ch _ o).2, ez] at ec
    refine ⟨⟨c - algebraMap Λ _ (Ω h) ^ D.clNo, Ideal.Quotient.eq.1 (congrArg Units.val ec)⟩, ?_⟩
    rw [Pi.pow_apply, ← pow_mul] at hu
    have := a.hecke (D.isLev S m) (mt mq.1 hq) hu (s m)
    rw [Units.val_mul, Units.val_pow_eq_pow_val, mul_left_comm _ c.1, top_eps D.X (D.isLev S m) (mt mq.1 hq) hu, mul_comm c.1] at this
    rwa [sub_add_cancel]
  obtain ⟨c, hc⟩ := Filter.skolem.1 key
  have := ae.map_htpy hc
  have cg {Y : ArtinAllFields.OperatorCalculus.Cx A} {a b a' b' : Y ⟶ Y} (h : ArtinAllFields.OperatorCalculus.Htpy a b) (e : a' = a) (e' : b' = b) : ArtinAllFields.OperatorCalculus.Htpy a' b' := by rwa [e, e']
  refine cg this ?_ ?_
  · exact ((patF_map_smul x t _).trans (by rw [map_natCast]; rfl)).symm
  · refine .trans ?_ (patF_map_scalar x (t * (((-1) ^ (N + 1)) ^ (e * D.clNo) * ((fun i => (c i).1) + algebraMap Λ _ (Ω h) ^ D.clNo)))).symm
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast, map_add, kills x k fun i => (c i).2, zero_add]; rfl

end ArtinAllFields.EF.Sh.Num
