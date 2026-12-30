import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.WideLevelSite
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.TwistWeights
namespace ArtinSoluble.L.Crys.Root
variable {p : ℕ} [Fact p.Prime] {C A : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  {R : Root p C A} {D D' : Setting p}

open WideLevels

theorem exists_ram (D : Setting p) : ∃ s : Set ℕ, s.Finite ∧ ∀ w : Place p, w.char ∉ Filter.Germ.const '' s → w.I ≤ D.K := by
  obtain ⟨S, l, k⟩ := LimitField.exists_level D.K
  refine ⟨_, l.finite.preimage (f := Filter.Germ.const) fun _ _ _ _ => Filter.Germ.const_inj.1, fun w n => ?_⟩
  obtain ⟨q, e⟩ | f := em w.IsFixed
  exacts [k w fun m => n ⟨q, ⟨w, m, e⟩, e.symm⟩, fun x m => D.K1_le_K (D.K1_fixed _ (Place.IsMoving.toAbsoluteGalois_eq_one_of_mem_inertia f m))]

theorem IsStep.exists_ω (s : R.IsStep D D') : ∃ ω : D.GK →ₜ* Cˣ, (∀ g, ω g = 1 ↔ g.1 ∈ D'.K) ∧ (∀ g, ω g ^ p = 1) ∧
    ∀ a g : D.GK, a.1 ∉ D'.K → ∃ n : ℕ, (a.1 ^ n)⁻¹ * g ∈ D'.K := by
  have := charZero_of_injective_algebraMap (algebraMap ℚ_[p] C).injective
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot C p
  let N := D'.K.toSubgroup.subgroupOf D.K.toSubgroup
  have : N.Normal := ⟨fun x m g => s.galois.conj_mem g g.2 x m⟩
  have := QuotientGroup.discreteTopology (N := N) (D'.K.isOpen.preimage continuous_subtype_val)
  have e : D.GK ⧸ N ≃* rootsOfUnity p C := mulEquivOfPrimeCardEq (p := p) s.degree z.card_rootsOfUnity
  exact ⟨ContinuousMonoidHom.comp ⟨(Subgroup.subtype _).comp e.toMonoidHom, continuous_of_discreteTopology⟩ ⟨QuotientGroup.mk' N, continuous_quot_mk⟩,
    fun g => (OneMemClass.coe_eq_one (x := e g)).trans (e.map_eq_one_iff.trans (QuotientGroup.eq_one_iff g)), fun g => (e g).2,
    fun a g n => (mem_powers_of_prime_card (G := D.GK ⧸ N) (g := a) (g' := g) s.degree ((QuotientGroup.eq_one_iff a).not.2 n)).imp fun n e => (QuotientGroup.eq (s := N) (a := a ^ n) (b := g)).1 e⟩

theorem Level.wild (L : R.Level D) {χ} (c : χ ∈ L.clean) (u : D.B.PrimesAboveP D.K) : Wild (χ (L.tor (D.B.loc D.K u.emb (L.base u)))) (WideLevels.red L.toAbove (D.B.loc D.K u.emb (L.base u))) :=
  (wild_loc _).2 fun j => red_ψ L.toAbove j _ ▸ L.base_ne χ c (u, j)

theorem Level.exists_up (L : R.Level D) (h : R.Above D') (le : D'.K.toSubgroup ≤ D.K) (hc : D.c⁻¹ * D'.c ∈ D.K) (pw : ∀ g : D.GK, g.1 ^ p ∈ D'.K) {ι : Type} [Finite ι] (i₀ : ι) (χ : ι → Chars L.G C)
    (c : ∀ i, χ i ∈ L.clean) : ∃ (L' : R.Level D') (φ : L'.G →ₜ* L.G), L.T ⊆ L'.T ∧ (∀ g, φ (L'.tor g) = L.tor ⟨g, le g.2⟩) ∧
      (L'.base (D'.B.pr D'.K R.g)).1 = (L.base (D.B.pr D.K R.g)).1 ^ p ∧ (∀ i, (χ i).comp φ ∈ L'.clean) := by
  have p0 := (Fact.out : p.Prime).pos
  let f := L.tor.comp ⟨Subgroup.inclusion le, continuous_inclusion le⟩
  let up (g : D.GK) : D'.GK := ⟨_, pw g⟩
  have fu : ∀ g, f (up g) = L.tor g ^ p := fun g => map_pow L.tor g p
  have has {P P' w} (a : Has P w) (k : ∀ g, P g → P' (up g)) : Has P' w := a.elim fun g m => ⟨up g, pow_mem m.1 p, k g m.2⟩
  have g : D'.IsGoodModulus L.T := ⟨⟨L.level.mono le, (h.R_eq.trans L.R_eq.symm).le.trans L.modulus.R_subset⟩, fun w m n => by
    obtain ⟨-, x, d, k⟩ := L.modulus.good w m n
    refine ⟨n, _, pow_mem d p, pw ⟨x, k.fst⟩, fun e => ((D.goodElt_pow k.fst p0.ne').2 k).snd (toTor_eq_one.2 fun a ha => toTor_eq_one.1 e (a ∘ Subgroup.inclusion le)
      ⟨ha.1.comp (continuous_inclusion le), fun x y => ha.2 ⟨x, le x.2⟩ ⟨y, le y.2⟩, fun w n x => ha.3 w n ⟨x, le x.2⟩, fun x y e => ?_⟩)⟩
    exact (ha.4 (⟨_, hc⟩ * ⟨x, le x.2⟩ * ⟨_, hc⟩⁻¹) ⟨y, le y.2⟩ (by simp [e, mul_assoc])).trans
      (congrArg (-·.toAdd) (map_conj (G := Multiplicative ℤ_[p]) ⟨.mk' (fun g => .ofAdd (a g)) ha.2, ha.1⟩ _ _)), fun w m n => (L.modulus.deep w m n).mono le⟩
  obtain ⟨w, ⟨wT, wn⟩, wi⟩ := L.τ_mem
  rw [pR_eq_of_above L.toAbove, ← pR_eq_of_above h] at wn
  replace wi : (up L.τ).1 ∈ w.I := pow_mem wi p
  have un : Unr L.T f := fun w n x m => L.tor_unr _ ⟨w, n, m⟩
  have one {k : D'.GK} (m : k.1 ∈ ramKer D'.K D'.pR) : WideLevels.red h k = 1 := by
    change ((R.ρ.res h.le k).map R.ι).map (IsJet.r (C := C)) = 1
    rw [(WideLevels.isRep h).ramKer D'.isGoodModulus_basePlaces.stable m]; simp
  have inf : ∀ i, ¬ IsOfFinOrder (χ i (f (up L.τ))) := fun i k => L.clean_τ _ (c i) (.of_pow (by rwa [fu, map_pow] at k) p0.ne')
  obtain ⟨Q, g', o, -, aux⟩ := widen g (q₀_set h) (P := fun x => ¬ IsOfFinOrder (f x) ∧ ∀ i, Wild (χ i (f x)) (WideLevels.red h x))
    (fun a x k => ⟨by rw [map_conj]; exact k.1, fun i => cls_wild h ((χ i).comp f) a x (k.2 i)⟩)
    (fun a k m => by simp only [map_mul, un.ram g.stable m, one (ramKer_mono le_rfl (Set.union_subset L.level.2 g.R_subset) m), mul_one, imp_self])
    (up L.τ) (Place.eps_eq_one_of_mem_I (wn ∘ .inl) wi) (toTor_inertia (wn ∘ .inl) wi) fun a => by
      simp only [map_mul, map_pow, one (I_le_ramKer _ wn ⟨wi, pw _⟩), one_pow, mul_one]
      exact (ev_inf (.inr fun k => inf i₀ ((χ i₀).toMonoidHom.isOfFinOrder k))).and (Filter.eventually_all.2 fun i => ev_wild _ _ (inf i))
  obtain ⟨Y⟩ := nonempty_tor g'.toIsLevel (pivotConjugates R D')
  obtain ⟨φ, e⟩ := Y.lift f (un.mono Set.subset_union_left) fun y ⟨a, m, e⟩ => by have := L.through a m; rwa [← e, Lines.inK_of_mem (le y.2)] at this
  have wu {i x} (k : Wild (χ i (L.tor x)) (WideLevels.red L.toAbove x)) : Wild (χ i (f (up x))) (WideLevels.red h (up x)) := by have := k.pow p0; rwa [← map_pow, ← map_pow, ← map_pow] at this
  have : ∀ u : D'.B.PrimesAboveP D'.K, ∃ b : u.K.fixingSubgroup, (∀ i, Wild (χ i (f (D'.B.loc _ u.emb b))) (WideLevels.red h (D'.B.loc _ u.emb b))) ∧ (u.emb = R.g → b.1 = (L.base (D.B.pr D.K R.g)).1 ^ p) := fun u => by
    by_cases e : u.emb = R.g
    · have d : ∀ x, D'.B.dec u.emb (x ^ p) = D.B.dec (D.B.pr D.K R.g).emb x ^ p := fun x => by rw [e, L.emb, h.B_eq, L.B_eq, map_pow]
      obtain ⟨b, q⟩ := (loc_range (up (D.B.loc _ _ (L.base (D.B.pr D.K R.g))))).1 (D'.B.mem_D.2 ⟨_, d _⟩)
      exact ⟨b, fun i => q ▸ wu (L.wild (c i) _), fun _ => D'.B.dec_injective u.emb ((congrArg Subtype.val q).trans (d _).symm)⟩
    obtain ⟨v, m⟩ := (D.B.isReps D.K).surj _ (D'.B.place_mem u.emb)
    obtain ⟨x, d, k⟩ := Has.conj (P := fun x => ∀ i, Wild (χ i (L.tor x)) (WideLevels.red L.toAbove x)) ⟨D.B.loc _ _ (L.base v), D.B.mem_D.2 ⟨_, rfl⟩, fun i => L.wild (c i) v⟩
      (fun a x k i => cls_wild _ ((χ i).comp L.tor) a x (k i)) m
    obtain ⟨b, q⟩ := (loc_range (up x)).1 (pow_mem d p)
    exact ⟨b, fun i => q ▸ wu (k i), fun k => (e k).elim⟩
  choose b wb eb using this
  have cl : ∀ i, Clean h Y (up L.τ) b ((χ i).comp φ) := fun i => by
    simp only [Clean, ContinuousMonoidHom.comp_toFun, e]
    exact ⟨inf i, fun u => wb u i, fun w m => m.1.elim (fun t => has (L.clean_tame _ (c i) w ⟨t, m.2⟩) fun x k => wu ((wild_red _).2 k.2)) fun q => (aux w q).mono fun _ k => k.2 i⟩
  refine ⟨WideLevels.level h Y g' _ b ((o.anti ((isLevel_pPlaces _).union (q₀_set h)).stable fun _ => .imp_left (L.level.2 ·)).mono Set.subset_union_right)
    ⟨w, ⟨.inl wT, wn⟩, wi⟩ ⟨_, cl i₀⟩ ?_ fun w m => ?_, φ, Set.subset_union_left, e, eb _ h.emb, cl⟩
  · obtain ⟨l, n, t⟩ := L.tame
    refine ⟨l.comp φ, fun z => n (ContinuousMonoidHom.ext (L.onto.forall.2 fun x => (pow_eq_one_iff_left p0.ne').1 (by rw [← map_pow, ← fu, ← e]; exact DFunLike.congr_fun z _))),
      fun u x => (congrArg l (e _)).trans (by_contra fun n => ?_)⟩
    obtain ⟨v, a, m, q⟩ := (D.B.isReps D.K).surj _ (D'.B.place_mem u.emb)
    obtain ⟨y, d, n⟩ := Has.conj ⟨⟨_, le (D'.B.loc _ _ x).2⟩, D'.B.mem_D.2 ⟨x.1, rfl⟩, n⟩ (cls_hom L.tor (l · ≠ 1)) ⟨_, inv_mem m, inv_smul_eq_iff.2 q.symm⟩
    obtain ⟨y, rfl⟩ := (loc_range y).1 d; exact n (t v y)
  · refine Has.mono (P := fun x => ¬ IsOfFinOrder (f x)) (m.1.elim (fun t => has (L.nonsplit w t) fun x n k => n ((fu x ▸ k).of_pow p0.ne').eq_one') fun q => (aux w q).mono fun _ => And.left)
      fun x n z => n (by rw [← e, z, map_one]; exact .one)

theorem Above.exists_level (h : R.Above D) : ∃ L : R.Level D, L.HasSpecial := by
  obtain ⟨T, F, τ, g, o, u, t, i, inf, ns⟩ := first (q₀_set h) (q₀_disj h)
  obtain ⟨Y⟩ := nonempty_tor g.toIsLevel (pivotConjugates R D)
  obtain ⟨l, e⟩ := Y.lift F u fun y m => (pivot_mem_decomposition h y m).elim fun w k => t w (.inr k.1.1) y k.2
  simp only [← e] at inf ns
  have tl : ∀ (u : D.B.PrimesAboveP D.K) g, l (Y.tor (D.B.loc D.K u.emb g)) = 1 := fun u g => (e _).trans (t _ (.inl (D.B.place_mem u.emb)) _ (dec_mem g h).1)
  obtain ⟨b, k⟩ := special h Y g τ o (D.B.pr D.K R.g) l tl inf ns
  let L := WideLevels.level h Y g τ b o i ((k 0).imp fun _ => And.left) ⟨l, by rintro rfl; exact inf IsOfFinOrder.one, tl⟩
    fun w m => (ns w m).mono fun x n z => n (by rw [z, map_one]; exact .one)
  refine ⟨L, fun j m => (k j).imp fun χ k => ⟨m, k.1, fun x => (congrArg (_ * ·) (red_ψ h j x)).trans ((congrArg Units.val (k.2.1 x)).trans (L.geo.eps_eq _).symm), fun u n σ a le q => ?_⟩⟩
  have := charZero_of_injective_algebraMap (algebraMap ℚ_[p] C).injective
  have := Int.cast_injective (q.symm.trans (wt_of_norm_zpow (k := (D.basic.top + 2 : ℕ)) _ ((LocalCharacterWeights.eventually_norm (p := p) (K := Base.PrimesAboveP.K u)).mono fun x e => by
    rw [zpow_natCast, map_pow, ← comp_cyc_eq_algebraNorm x e]; exact congrArg Units.val (k.2.2 u n (art _ x))) σ))
  have : a ≤ D.basic.top + 1 := le_of_abs_le le
  omega

theorem Level.step (L : R.Level D) (sp : L.HasSpecial) (h : R.Above D') (s : R.IsStep D D') {χ} (c : χ ∈ L.clean) :
    ∃ (L' : R.Level D') (E : L.geo.Step L'.geo), L'.HasSpecial ∧ χ.comp E.φ ∈ L'.clean ∧
      ((∀ u ≠ L.site.v, L.site.GeneralAt u χ) → ∀ u ≠ L'.site.v, L'.site.GeneralAt u (χ.comp E.φ)) := by
  obtain ⟨ω, ker, pow, gen⟩ := s.exists_ω
  obtain ⟨σ, σm, σn⟩ := s.nonsplit
  have le := s.galois.le
  choose η k using fun i : L.site.up => sp i i.2
  obtain ⟨L', φ, sub, e, bv, cl⟩ := L.exists_up h le s.c (fun g => (ker (g ^ p)).1 (by rw [map_pow, pow])) none (Option.elim' χ η) (Option.forall.2 ⟨c, fun i => (k i).clean⟩)
  have same {X : Type} (F : Base p → 𝔾 p → X) : F D'.B (D'.B.pr D'.K R.g).emb = F D.B (D.B.pr D.K R.g).emb := by rw [h.emb, L.emb, h.B_eq, L.B_eq]
  have bl : L.site.Below L'.site := ⟨(D.B.fld_mono le _).trans (same (·.fld D'.K ·)).ge,
    fun j x y q => (congrFun (same fun B g x => R.ψ (B.place g) j (B.dec g x)) y.1).trans (by rw [← q]; rfl), fun j => same fun B g => R.seed.w (B.place g) j,
    congrArg Basic.top (h.basic_eq.trans L.basic_eq.symm), rfl⟩
  have dv : ∀ (x : L.site.H L.site.v) (y : L'.site.H L'.site.v), x.1 = y.1 → (L.geo.dec _ x).1 = L'.geo.dec _ y := fun x y q => congr (same fun B g => ⇑(B.dec g)).symm q
  have ge : ∀ χ, (∀ u ≠ L.site.v, L.site.GeneralAt u χ) → ∀ u ≠ L'.site.v, L'.site.GeneralAt u (χ.comp φ) := fun χ k => by
    suffices ∀ B, B = D.B → ∀ u ≠ B.pr D'.K R.g, ∀ (σ : Emb p u.K) (a : ℤ), |a| ≤ L'.site.top + 1 → wt (B.comp u.emb ((χ.comp φ).comp L'.tor)) σ ≠ a from this _ (h.B_eq.trans L.B_eq.symm)
    rintro _ rfl u n τ
    obtain ⟨τ, q⟩ := wt_below le (χ.comp L.tor) ((χ.comp φ).comp L'.tor) (fun x => congrArg χ (e x)) (D.B.pr D.K u.emb).prime_of_embedding_eq.symm τ
    rw [q, bl.top]
    refine k _ (fun q => n ?_) τ
    obtain ⟨t, x, m, q⟩ := D.B.pr_eq_iff_exists_mul.1 q.symm
    obtain ⟨n, m⟩ := gen ⟨_, σm⟩ ⟨x, m⟩ σn
    exact u.prime_of_embedding_eq.symm.trans (D.B.pr_eq_iff_exists_mul.2 ⟨t * σ ^ n, _, m, q.trans (by dsimp only; rw [← map_pow, ← L.B_eq]; simp [Base.dec_apply, mul_assoc, -map_pow])⟩).symm
  obtain ⟨r, fin, ram⟩ := exists_ram D'
  obtain ⟨σ', eσ⟩ := (loc_range (B := D.B) (g := (D.B.pr D.K R.g).emb) ⟨_, σm⟩).1 (by rw [L.emb, L.B_eq]; exact R.D.B.mem_D.2 ⟨_, rfl⟩)
  have s₁ : L'.T ⊆ primesOf D.K L'.T := fun w m => ⟨w, m, 1, one_mem _, one_smul _ _⟩
  have pv {D} (L : R.Level D) (a m) : ⟨_, (L.good a m).fst⟩ ∈ L.geo.pivots := ⟨(congrArg L.tor (Lines.inK_of_mem _)).symm.trans (L.through a m), a, m, by rw [inv_mul_cancel]; exact one_mem _⟩
  refine ⟨L', {
    below := bl, le, ω, σ := σ', ker, pow, sub, φ, φ_tor := e, dec_v := dv, base_v := bv, place_v := same Base.place, ρ_eq := fun _ => rfl
    ω_σ := fun z => σn ((ker _).1 ((congrArg ω eσ).symm.trans z))
    T₀_eq := (pR_eq_of_above h).trans (pR_eq_of_above L.toAbove).symm
    T₁ := primesOf D.K L'.T ∪ Place.char ⁻¹' (Filter.Germ.const '' r)
    level := IsLevel.union ⟨isPrimeSet_primesOf _ L'.level.finite, L'.level.2.trans s₁⟩ ⟨fun g _ w m => by simpa using m, (fin.image _).subset (Set.image_preimage_subset _ _)⟩
    sub₁ := s₁.trans Set.subset_union_left
    unr := fun w n => inf_le_left.trans (ram w (n ∘ .inr))
    small := fun w m => m.symm.imp (fun ⟨l, _, e⟩ => ⟨l, e.symm⟩) fun ⟨v, m, g, k, e⟩ => ⟨g⁻¹, inv_mem k, by rwa [← e, inv_smul_smul]⟩
    pivot := ⟨_, pv L 1 (one_mem _), fun g m => ⟨_, pv L' g (L.le m), by simp⟩⟩ }, fun i m => ⟨(η ⟨i, m⟩).comp φ, m, cl (some ⟨i, m⟩), fun y => ?_, ge _ (k ⟨i, m⟩).other⟩, cl none, ge χ⟩
  let x : L.site.H L.site.v := ⟨y.1, IntermediateField.fixingSubgroup_le bl.le y.2⟩
  have := (k ⟨i, m⟩).eq x
  rw [L.site.eps_eq] at this
  rw [L'.site.eps_eq, Site.ψ₀, bl.ψ i x y rfl]
  exact (congrArg (fun z => (η _ z).1 * _) ((e _).trans (congrArg L.tor (Subtype.ext (dv x y rfl).symm)))).trans this

end ArtinSoluble.L.Crys.Root
