import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ThetaLift.RankOneTorus.Fibre
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DerivedInvariantsMain
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneChains.Operators
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Zeta.ZetaThetaLift.RankOneTorus
open Ch ArtinAllFields.Cx Lc
open scoped RankOneChains.LatticeCoefficients
variable {p q : ℕ} [hp : Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] {X : Side p K} {S : Set (Pl K)}
  {χ : (Af K)ˣ →* Rˣ} {O : Subgroup (GA K 1)} {τ : Chr q K} {e : ℤ}

theorem exists_units (hτ : IsRetr p S τ) (ch : (p : R) = 0) : ∃ Q : Finset (GA K 1 ⧸ (small X S τ).comap (part S)),
    (∀ x, x ∈ Q ↔ x.out ∈ unitsOn S) ∧ ∀ a : R, algebraMap R _ a ∣ ∑ u ∈ Q, chr X S (univ R τ) u.out → IsUnit a := by
  have o : IsOpen ((small X S τ).comap (part S) : Set (GA K 1)) := (isOpen_small X hτ).preimage (continuous_part S)
  have le : (small X S τ).comap (part S) ≤ unitsOn S ⊓ (tau X S τ).ker := fun u h => ⟨h.1, (tau_part X u).symm.trans h.2.1⟩
  have root (u) (h : u ∈ unitsOn S ⊓ (tau X S τ).ker) : u ^ p ∈ (small X S τ).comap (part S) → u ∈ (small X S τ).comap (part S) :=
    fun ⟨_, _, k, m⟩ => ⟨h.1, (tau_part X u).trans h.2, k + 1, by rwa [pow_succ', pow_mul, ← map_pow]⟩
  have eq (u : GA K 1) : (part S u)⁻¹ * u ∈ (small X S τ).comap (part S) := by simp [part_part]
  generalize (small X S τ).comap (part S) = N at o le root eq ⊢
  have := QuotientGroup.discreteTopology o
  have mem {V} (h : N ≤ V) (x : GA K 1 ⧸ N) : x ∈ V.map (QuotientGroup.mk' N) ↔ x.out ∈ V := by
    refine ⟨?_, fun m => ⟨_, m, x.out_eq⟩⟩
    rintro ⟨y, m, rfl⟩
    obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul N y
    rw [QuotientGroup.mk'_apply, e]; exact mul_mem m (h u.2)
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset (GA K 1 ⧸ N), ∀ x, x ∈ Q ↔ x.out ∈ unitsOn S :=
    (((isCompact_cong (p := 1)).image (QuotientGroup.continuous_mk (N := N))).finite_of_discrete.subset
      (t := {x | x.out ∈ unitsOn S}) fun x h => ⟨part S x.out, h, (QuotientGroup.eq.2 (eq _)).trans x.out_eq⟩).exists_finset
  refine ⟨Q, hQ, fun a ⟨b, e⟩ => ?_⟩
  let V := (unitsOn S ⊓ (tau X S τ).ker).map (QuotientGroup.mk' N)
  have hV (x) : x ∈ Q.filter (fun x => tau X S τ x.out = 1) ↔ x ∈ V := by rw [Finset.mem_filter, hQ]; exact (mem le x).symm
  have : Fintype V := .ofFinset _ hV
  have nd : ¬ p ∣ Fintype.card V := fun h => by
    obtain ⟨⟨x, hx⟩, e⟩ := exists_prime_orderOf_dvd_card p h
    rw [Subgroup.orderOf_mk, orderOf_eq_prime_iff] at e
    obtain ⟨u, m, rfl⟩ := hx
    exact e.2 ((QuotientGroup.eq_one_iff u).2 (root u m ((QuotientGroup.eq_one_iff _).1 e.1)))
  have u := (hp.out.coprime_iff_not_dvd.2 nd).cast (R := R)
  rw [ch, isCoprime_zero_left, Fintype.card_of_subtype _ hV] at u
  have c (u) : chr X S (univ R τ) u = .single (tau X S τ u) 1 := rfl
  rw [← Algebra.smul_def] at e
  exact isUnit_of_dvd_unit ⟨b.coeff 1, by simpa [c, Finsupp.single_apply] using congrArg (·.coeff 1) e⟩ u

theorem exists_torus [Algebra ℤ_[p] R] (hτ : IsRetr p S τ) (ch : (p : R) = 0) {l : List (GA K 1)} (hl : ∀ g ∈ l, tau X S τ g = 1) :
    ∃ β : Fix R q (line X S (univ R τ)).Ch, β ∈ DifferentialGrading.X l.length ∧ d β = 0 ∧ β 0 = tor (Sys.of _ · 1) l [1] := by
  obtain ⟨ι, hι⟩ := exists_section X hτ
  have v : (line X S (univ R τ)).Valid := by apply valid_line
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Representation (Cyc R q) (GA K 1) (line X S (univ R τ)).Ch, ∀ g x, ρ g x = MonoidAlgebra.of R _ (tau X S τ g⁻¹) • x :=
    ⟨(algebraMap (Cyc R q) _).toMonoidHom.comp ((chr X S (univ R τ)).comp invMonoidHom), fun _ _ => rfl⟩
  have c : IsCoc ρ [] (Sys.of _ · 1) 0 := by
    refine ⟨Sys.of_nil, fun s => Sys.of_mem (by ring), fun g s => ?_, fun s => sub_eq_zero.2 (v.d_of trivial)⟩
    rw [hρ, ← ((line X S (univ R τ)).isCo_of.lin s).smul _ 1 trivial, ← v.of_act g (s := s) trivial]
    exact congrArg _ (show 1 = chr X S (univ R τ) g * (chr X S (univ R τ) g⁻¹ * 1) by rw [mul_one, ← map_mul, mul_inv_cancel, map_one])
  replace c := c.tor l
  rw [zero_add] at c
  exact exists_fix v.isDifferentialGraded₂ (IsCyc.per_mul ⟨p, hp.out, ch, hτ.pow⟩) ι⁻¹ c.nil c.deg (fun g s => by rw [c.eqv, hρ, MonoidHom.inv_apply, inv_inv, hι])
    fun s => sub_eq_zero.1 (kill_rel (AddMonoidHom.id _) (fun g m x => by rw [hρ, map_inv, hl g m, inv_one, map_one, one_smul]) (c.closed s))

variable (R X S O) in
abbrev forgetBaseVertices : ((one X S O).cov R (fun a b : GA K 1 => a * b)).Ch →ₗ[R] (RankOneFibre R X S O).Ch := Sys.map _ _ Prod.fst id

structure IsOne (e : ℤ) (y : (RankOneFibre R X S O).Ch) : Prop where
  exact : ∀ m > e, ExactAt (RankOneFibre R X S O).Ch m
  fixed : ∀ g, ∃ w, shift R X S O g y - y = d w
  dvd : ∀ {a c : R} {x w}, x ∈ DifferentialGrading.X e → d x = 0 → c • y = a • x + d w → a ∣ c

omit hp in
theorem dvd_of_cls {G I 𝒜 Y : Type} [Group G] {𝔉 : Fib G I} {D} {α : G →* Equiv.Perm 𝒜} {good f} {ρ : Representation R G (Y → R)} {mv 𝒮 ℓ u}
    (hf : 𝔉.IsFund D α good f) (s : IsSoft α good ρ mv 𝒮 ℓ) {x y w : (𝔉.sys (fun γ => ρ γ) 𝒮).Ch}
    (hy : IsSection α ρ 𝒮 ℓ u ∧ ∃ z, y = 𝔉.cls f ℓ (Sys.of _) u + d z) {a c : R} (deg : x ∈ DifferentialGrading.X D) (cy : d x = 0)
    (e : c • y = a • x + d w) (t) : a ∣ c * u t := by
  have dg := (Fn.valid_sys hf.valid s.stable).isDifferentialGraded₂
  have smul (r : R) {u} {y : (𝔉.sys (fun γ => ρ γ) 𝒮).Ch} : (IsSection α ρ 𝒮 ℓ u ∧ ∃ z, y = 𝔉.cls f ℓ (Sys.of _) u + d z) →
      IsSection α ρ 𝒮 ℓ (r • u) ∧ ∃ z, r • y = 𝔉.cls f ℓ (Sys.of _) (r • u) + d z := by
    rintro ⟨hu, z, rfl⟩
    have lin (𝒮 : Submodule R (Y → R)) : LinOn 𝒮 (r • ·) := ⟨fun _ _ _ _ => smul_add .., fun _ _ _ => smul_comm ..⟩
    have k := hf.toIsFam.cls_map s s hu (lin _) (fun _ => 𝒮.smul_mem r) fun γ h _ => ((ρ γ).map_smul r h).symm
    have eq (y) : ∑ᶠ a, (r • {y | ℓ y = a}.indicator u) y = (r • u) y := by
      rw [finsum_eq_single _ (ℓ y) fun a ne => by simp [ne.symm]]; simp
    simp only [eq] at k
    obtain ⟨sec, z', e⟩ := k
    have m : (𝔉.sys (fun γ => ρ γ) 𝒮).IsMap (𝔉.sys (fun γ => ρ γ) 𝒮) id id (r • ·) := ⟨fun _ _ => rfl, fun _ _ => lin _,
      fun γ _ _ h _ => ((ρ γ).map_smul r h).symm, fun _ _ _ h => by rw [List.map_id]; exact Submodule.smul_mem _ r h,
      fun _ _ _ _ h => by rw [List.map_id]; exact Submodule.smul_mem _ r h⟩
    have e' : Sys.map _ _ id (r • ·) _ = _ := hf.toIsFam.desc_cls s hu (m.isCo (Sys.isCo_of _))
    rw [show Sys.map _ _ id (r • ·) = r • LinearMap.id from Sys.hom_ext fun t _ a h =>
      (m.map_of h).trans (by rw [List.map_id]; exact ((Sys.isCo_of _).lin t).smul r a h)] at e'
    simp only [List.map_id, LinearMap.smul_apply, LinearMap.id_apply] at e'
    exact ⟨sec, r • z - z', by rw [smul_add, e', show 𝔉.cls f ℓ (Sys.of _) (r • u) = _ from e, map_sub, dg.d_smul]; abel⟩
  obtain ⟨v, hv, -⟩ := hf.top s deg cy
  obtain ⟨sec, z, hz⟩ := smul c hy
  exact ⟨v t, congrFun ((hf.top s (dg.smul_mem a deg) (by rw [dg.d_smul, cy, smul_zero])).unique
    ⟨sec, z - w, by rw [map_sub, ← add_sub_assoc, ← hz, e, add_sub_cancel_right]⟩ (smul a hv)) t⟩

omit hp in
theorem valid_base : (triv R fun a b : GA K 1 => a * b).Valid :=
  ⟨one_mul, mul_assoc, fun _ _ => mul_eq_right.1, fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ _ => le_rfl, fun _ _ _ _ => le_rfl, fun _ _ _ => id, fun _ _ _ => id⟩

variable (R S) in
theorem exists_pull (t : Kron.IsTest .univ (O : Set (GA K 1))) (gd : ∀ a : GA K 1, a • (O : Set (GA K 1)) ∈ X.good) :
    ∃ F, (one X S O).IsLift (· * ·) (deg K - 1) F ∧ IsOne (deg K - 1) (forgetBaseVertices R X S O (F [1])) := by
  have := X.totallyComplex
  obtain ⟨f, hf : (one X S O).𝔉.IsFund _ (one X S O).lat X.good f⟩ := exists_fund_tits (X.latAct (N := 1))
  have v : (one X S O).Valid := by apply valid_one
  have fin := X.finite_classes t.isOpen
  obtain ⟨F, l, c⟩ := v.exists_lift (valid_base (R := R)) hf (U := O) le_rfl t gd fin 1
  have s := (one X S O).soft (R := R) (V := O) le_rfl t.isOpen gd
  have hu := CorrespondenceFibre₃.isSection (C := one X S O) (V := O) le_rfl t fin (1 : R)
  rw [show (deg K - 1 : ℤ) = (dimX K 1 - 1 : ℕ) by simp [dimX, Nat.cast_sub Fintype.card_pos]]
  have c1 : ∃ z : (RankOneFibre R X S O).Ch, forgetBaseVertices R X S O (F [1]) = (one X S O).𝔉.cls f (· • (O : Set (GA K 1))) (Sys.of _) (fun _ : GA K 1 => (1 : R)) + d z := c 1
  obtain ⟨z, hz⟩ := c1
  refine ⟨F, l, fun _ => hf.exactAt s, fun g => ?_, fun m cy e => by simpa only [mul_one] using dvd_of_cls hf s ⟨hu, z, hz⟩ m cy e 1⟩
  obtain ⟨w, hw⟩ := (cls_pre (R := R) (mv := (one X S O).mv) (mv' := (one X S O).mv) (S := sc R O) (S' := sc R O) (fun y : GA K 1 => y * g) (mv_mul g)
    (fun _ => sc_shift g) hf.toIsFam s s hu ⟨z, hz⟩).2
  exact ⟨w - z, (congrArg₂ HSub.hSub hw hz).trans (by rw [map_sub, add_sub_add_left_eq_sub])⟩

omit hp in
theorem isMap_forgetBaseVertices : ((one X S O).cov R (fun a b : GA K 1 => a * b)).IsMap (RankOneFibre R X S O) id Prod.fst id := CorrespondenceFibre₃.isMap_fst

theorem isCoc_lift {F} (l : (one X S O).IsLift (· * ·) e F) : IsCoc ((shift R X S O).comp (part S)) [] (fun s => forgetBaseVertices R X S O (F s)) e := by
  have v : (one X S O).Valid := by apply valid_one
  have h : IsHom 0 (forgetBaseVertices R X S O) := isMap_forgetBaseVertices.isHom (v.cov valid_base) rankOneFibre_valid
  refine ⟨by rw [l.nil, map_zero], fun s => by simpa only [add_zero] using h.deg (l.deg s), fun g s => ?_,
    fun s => sub_eq_zero.2 (by rw [h.comm, l.closed, ArtinSoluble.Z.K.map_cob (forgetBaseVertices R X S O)])⟩
  rw [l.eqv]
  refine (map_map isMap_forgetBaseVertices (v.isMap_deck valid_base g) _).trans (.trans ?_ (map_map (isMap_shift (part S g)) isMap_forgetBaseVertices _).symm)
  exact congrArg₂ (fun a b => Sys.map _ (RankOneFibre R X S O) a b (F s)) (funext fun i => v.fib.act_one i.1) (funext₂ fun h y => by simp)

variable [Algebra ℤ_[p] R] (sm : IsLastVectorLevel X S χ O) (ok : RankOneChains.Ok p S χ)
include sm ok

omit hp [Algebra ℤ_[p] R] sm ok in
theorem av_translate (f : GA K 1 → R) (g h a) : av X S χ O (fun y => f (g * y * h)) a = av X S χ O f (g * a * h) :=
  congrArg (avg X S χ O) (funext fun t => congrArg f (by rw [← mul_assoc, mul_right_comm]))

theorem isMap_push : ((one X S O).tot (line X S χ)).IsMap (X.one S χ) Prod.fst Prod.fst (av X S χ O) := by
  have sub (s) : ((one X S O).tot (line X S χ)).sub s = sc R O := if_pos trivial
  refine ⟨fun _ _ => rfl, fun s _ => by rw [sub]; exact linOn_av_sc sm ok, fun γ s _ f h => ?_, fun s _ f h => av_mem_ps sm ok f ((sub s).le h), fun s _ f _ n => ?_⟩
  · refine ((linOn_av_sc sm ok).smul (chr X S χ γ.2) _ (translate_mem_schwartzOnQuotient ((sub s).le h) (X.emb γ.1)⁻¹ (h := part S γ.2) fun _ m => ⟨m, .all _ _⟩)).trans (funext fun a => ?_)
    rw [Pi.smul_apply, av_translate]
    exact ps_right (av_mem_ps sm ok f ((sub s).le h)) _ _
  · have : f = 0 := (CorrespondenceFibre₃.mem_null.1 n).elim (fun b => eq_zero_of_mem_fibre_null (X := X) (S := S) (O := O) (Fn.mem_null.2 fun _ => b)) funext
    rw [this, (linOn_av_sc sm ok).zero]; exact zero_mem _

theorem push_real {F} (l : (one X S O).IsLift (· * ·) e F) : IsHom e (push₁ X S χ O ∘ₗ (one X S O).real _ F) ∧
    ∀ s, (push₁ X S χ O ∘ₗ (one X S O).real _ F) (Sys.of _ s 1) = Sys.map _ _ id (av X S χ O) (forgetBaseVertices R X S O (F s)) := by
  have v : (one X S O).Valid := by apply valid_one
  have w : (line X S χ).Valid := by apply valid_line
  have h := ((isMap_push sm ok).isHom (v.tot w) (BorelIwasawa.valid_sys X)).comp (v.isHom_real w (𝒮 := ⊤) (fun _ => rfl) l)
  rw [add_zero] at h
  refine ⟨h, fun s => (congrArg (push₁ X S χ O) (v.real_of w (𝒮 := ⊤) (fun _ => rfl) l.toIsLoc trivial)).trans ?_⟩
  refine (map_map (isMap_push sm ok) (CorrespondenceFibre₃.isMap_tens w (b := 1) fun _ => trivial) _).trans (.trans ?_ (map_map (isMap_average sm ok) isMap_forgetBaseVertices _).symm)
  simp only [smul_eq_mul, mul_one]; rfl

theorem chr_smul_map_av_shift (g x) : chr X S χ g • Sys.map _ (X.one S χ) id (av X S χ O) (shift R X S O g x) = RankOneChains.tr X S χ g (Sys.map _ _ id (av X S χ O) x) := by
  have m := RankOneChains.LatticeCoefficients.isMap_tr X ok g
  induction x using Sys.Ch.ind with
  | add x y a b => simp only [map_add, smul_add, a, b]
  | of s f h =>
    have k := of_sub h
    rw [shift_of k, (isMap_average sm ok).map_of h, (isMap_average sm ok).map_of (to_sub (sc_shift g k)), m.map_of (av_mem_ps sm ok f k), List.map_id, List.map_id,
      ← ((X.one S χ).isCo_of.lin s).smul _ _ (av_mem_ps sm ok _ (sc_shift g k))]
    refine congrArg _ (funext fun a => ?_)
    rw [← ps_right (av_mem_ps sm ok f k) _ g, mul_right_comm, mul_assoc, part_mul_compl]
    exact congrArg (chr X S χ g * ·) (by simpa only [one_mul] using av_translate (X := X) (S := S) (χ := χ) (O := O) f 1 g a)

theorem top_class {Φ} (c : IsCoc ((shift R X S O).comp (part S)) [] Φ e) (o : IsOne e (Φ [1])) {π : Pl K → GA K 1} (t : ∀ v, chr X S χ (π v) = 1)
    (hπ : ∀ v w, nu w (π v) = if w = v then 1 else 0) {T : Finset (Pl K)} (hT : ∀ v, v ∈ T ↔ v ∈ S)
    {Q : Finset (GA K 1 ⧸ O.comap (part S))} (hQ : ∀ x, x ∈ Q ↔ x.out ∈ unitsOn S) {ω : (X.one S χ).Ch}
    (hω : ω = Sys.map _ _ id (av X S χ O) (tor Φ (T.toList.map π) [1])) :
    (∀ g, ∃ w, RankOneChains.tr X S χ g ω - ω = d w) ∧ ∀ (a : R) x w, d x = 0 → ω = a • x + d w → a ∣ ∑ u ∈ Q, chr X S χ u.out := by
  have dg := (rankOneFibre_valid (R := R) (X := X) (S := S) (O := O)).isDifferentialGraded₂
  have hρ (g) : IsHom 0 ((shift R X S O).comp (part S) g) := isHom_shift _
  have r := reg sm hπ T.nodup_toList (by simp [hT])
  have fix (g) := tor_fixed dg hρ c o.exact (isHom_shift g) (fun h => rep_comm (shift R X S O) g (part S h)) (o.fixed g) r
  have key {g h} (u : chr X S χ g = 1) (e : part Sᶜ g = part Sᶜ h) (x) :
      Sys.map _ _ id (av X S χ O) (shift R X S O g x) = RankOneChains.tr X S χ h (Sys.map _ _ id (av X S χ O) x) := by
    have := chr_smul_map_av_shift sm ok g x
    rwa [u, one_smul, RankOneChains.tr, e] at this
  refine ⟨fun g => ?_, fun a x w cy eq => ?_⟩
  · obtain ⟨w, m⟩ := fix (part Sᶜ g)
    have k := kill_rel ((RankOneFibre R X S O).map (X.one S χ) id (av X S χ O)) (List.forall_mem_map.2 fun v _ x => by
      rw [MonoidHom.comp_apply, key (h := 1) (by simpa [chr, cls_part, part_part] using t v) (by simp [part_part]), ← key (map_one _) rfl, map_one]; rfl) m
    rw [map_sub, map_sub, key (h := g) (by simp [chr, cls_part, part_part]) (by simp [part_part]), ← hω, sub_eq_zero,
      ← ((isMap_average sm ok).isHom rankOneFibre_valid (BorelIwasawa.valid_sys X)).comm] at k
    exact ⟨_, k⟩
  obtain ⟨σ, hd, hσ⟩ := exists_back sm ok (rel ((shift R X S O).comp (part S)) (T.toList.map π)).mkQ (fun a =>
    have m (V : Subgroup (GA K 1)) (h : ∀ v ∈ T, π v ∈ V) : ∏ v ∈ T, π v ^ nu v a ∈ V := V.prod_mem fun v k => zpow_mem (h v k) _
    ⟨∏ v ∈ T, π v ^ nu v a, m (chr X S χ).ker fun v _ => t v, part_mem_iff.2 fun v hv => by rw [nu_mul, nu_part, nu_prod]; simp [hv, hπ, hT],
      fun x => (Submodule.Quotient.eq _).2 (sub_mem_rel (ρ := (shift R X S O).comp (part S))
        (m _ fun v h => Subgroup.subset_closure (List.mem_map_of_mem (Finset.mem_toList.2 h))) x)⟩) hQ
  obtain ⟨x', ex, dx⟩ := hd x
  obtain ⟨w', -, dw⟩ := hd w
  choose z hz using fix
  rw [cy, map_zero] at dx
  replace eq := congrArg σ eq
  rw [map_add, map_smul, ex, dw, ← map_smul, ← map_add, hω, ← σ.comp_apply, hσ] at eq
  obtain ⟨_, m, _, cy, eq⟩ := tor_dvd dg hρ c r (a := a) (c := ∑ u ∈ Q, chr X S χ u.out) (w := w' - ∑ u ∈ Q, chr X S χ u.out • z (part S u.out))
    ((Submodule.Quotient.mk_eq_zero _).1 dx.symm) (by
      convert sub_mem ((Submodule.Quotient.eq _).1 eq)
        (Submodule.sum_mem _ (t := Q) fun u _ => Submodule.smul_mem _ (chr X S χ u.out) (hz (part S u.out))) using 1
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sub, map_sum, dg.d_smul, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]; abel)
  exact o.dvd m cy eq

end ArtinAllFields.Zeta.ZetaThetaLift.RankOneTorus
