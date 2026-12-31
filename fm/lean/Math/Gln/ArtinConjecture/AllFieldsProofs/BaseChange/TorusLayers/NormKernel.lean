import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TorusLayers.Conjugation
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TorusLayers.Procyclic
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TorusHomComponents
open ArtinAllFields ArtinAllFields.BaseChange₃ ArtinSoluble Fld
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S : F.Lev} {ψ ξ : F.G → ℤ_[p]} {ψ' : F'.G → ℤ_[p]} {n N : ℕ} {g₀ : F.G}

theorem prod_loc {ι : Type} (s : Finset ι) (w : Place p) (e : ι → 𝔾 p) (he : ∀ i ∈ s, e i ∈ w.D ⊓ F'.G) (l : IsLayer ψ n ψ') :
    ∃ E₀ ∈ w.D ⊓ F'.G, (∏ i ∈ s, (S.above l.le).loc w (e i)) = (S.above l.le).loc w E₀ ∧ (∏ i ∈ s, S.loc w (e i)) = S.loc w E₀ := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨1, one_mem _, by simp [loc_one], by simp [loc_one]⟩
  | insert a s hn ih =>
    obtain ⟨E₀, hE, h1, h2⟩ := ih fun i hi => he i (Finset.mem_insert_of_mem hi)
    have ha := he a (Finset.mem_insert_self _ _)
    refine ⟨e a * E₀, mul_mem ha hE, ?_, ?_⟩
    · rw [Finset.prod_insert hn, h1, (S.above l.le).loc_mul ha hE]
    · rw [Finset.prod_insert hn, h2, S.loc_mul ⟨ha.1, l.le ha.2⟩ ⟨hE.1, l.le hE.2⟩]

theorem ker_mem (hψ : ψ ∈ S.homs ℤ_[p]) (l : IsLayer ψ n ψ') (h₀ : ψ g₀ = 1)
    (hg : ∀ a ∈ F'.G, (g₀ : 𝔾 p) * a * (g₀ : 𝔾 p)⁻¹ ∈ F'.G) (V : OpenSubgroup (S.above l.le).H)
    (hV : ∀ y, (S.above l.le).levelConjugationHom (S.above l.le) g₀ hg y / y ∈ V) {x : (S.above l.le).H}
    (hx : (S.above l.le).mapH S l.le x = 1) : x ∈ V := by
  classical
  let S' := S.above l.le
  have memS : ∀ {w}, w ∈ S' ↔ w ∈ S := Iff.rfl
  have stepg : ∀ (k : ℕ) (w : Place p) (a : 𝔾 p), w ∈ S' → a ∈ F'.G →
      S'.loc (((g₀ : 𝔾 p) ^ k) • w) ((g₀ : 𝔾 p) ^ k * a * ((g₀ : 𝔾 p) ^ k)⁻¹) / S'.loc w a ∈ V := fun k w a hw ha => by
    rw [← (conjH_iterate S' hg (fun w hw => (memS.2 ((S.smul_mem_iff g₀.2).2 (memS.1 hw)))) hw ha k).1]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← div_mul_div_cancel _ ((⇑(S'.levelConjugationHom S' g₀ hg))^[k] (S'.loc w a))]
      exact V.mul_mem (hV _) ih
  have inv : ∀ g ∈ F.G, ∀ w ∈ S, ∀ a ∈ F'.G, S'.loc (g • w) (g * a * g⁻¹) / S'.loc w a ∈ V := fun g hg' w hw a ha => by
    obtain ⟨k, hk⟩ := exists_pow_mul_mem hψ l (g := g₀) (h := ⟨g, hg'⟩) (by rw [h₀]; exact one_dvd _)
    rw [show (((g₀ ^ k)⁻¹ * ⟨g, hg'⟩ : F.G).1) = ((g₀ : 𝔾 p) ^ k)⁻¹ * g by simp] at hk
    have h1 := stepg k ((((g₀ : 𝔾 p) ^ k)⁻¹ * g) • w) ((((g₀ : 𝔾 p) ^ k)⁻¹ * g) * a * (((g₀ : 𝔾 p) ^ k)⁻¹ * g)⁻¹)
      ((S'.smul_mem_iff hk).2 (memS.2 hw)) (mul_mem (mul_mem hk ha) (inv_mem hk))
    rw [S'.loc_smul hk, ← mul_smul] at h1
    convert h1 using 2
    congr 1 <;> group
  obtain ⟨c, hc, e⟩ := S'.exists_prod_loc x
  let g : S'.primes → 𝔾 p := fun u => F.mover u.1.place
  have hgF : ∀ u, g u ∈ F.G := fun u => F.mover_mem _
  let ed : S'.primes → 𝔾 p := fun u => g u * c u * (g u)⁻¹
  have hsm : ∀ u, g u • u.1.place = (F.prime u.1.place).place := fun u => F.mover_smul _
  have hed : ∀ u, ed u ∈ (F.prime u.1.place).place.D ⊓ F'.G := fun u =>
    ⟨by rw [← hsm u]; exact Place.conj_mem_D_smul.2 (hc u).1, conj_mem_layer hψ l (hgF u) (hc u).2⟩
  have hwS : ∀ u : S'.primes, u.1.place ∈ S := fun u => memS.1 ((Lev.mem_primes _).1 u.2)
  have hN : ∀ u, S'.mapH S l.le (S'.loc u.1.place (c u)) = S.loc (F.prime u.1.place).place (ed u) := fun u => by
    rw [S'.levelNormHom_loc S l.le ((Lev.mem_primes _).1 u.2) (hc u).2, ← hsm u, S.loc_smul (hgF u)]
  let pf : S'.primes → S.primes := fun u => ⟨F.prime u.1.place, S.prime_mem_primes.2 (hwS u)⟩
  rw [e]
  rw [← Finset.prod_fiberwise Finset.univ pf]
  refine V.toSubgroup.prod_mem fun v _ => ?_
  let s := Finset.univ.filter fun u => pf u = v
  have hsv : ∀ u ∈ s, F.prime u.1.place = v.1 := fun u hu => congrArg Subtype.val (Finset.mem_filter.1 hu).2
  have h2 : ∀ u ∈ s, S'.loc u.1.place (c u) / S'.loc v.1.place (ed u) ∈ V := fun u hu => by
    have := V.inv_mem (inv (g u) (hgF u) _ (hwS u) (c u) (hc u).2)
    rw [inv_div, hsm u, hsv u hu] at this
    exact this
  obtain ⟨E₀, hE, h3, h4⟩ := prod_loc s v.1.place ed (fun u hu => hsv u hu ▸ hed u) l
  have h5 : S.loc v.1.place E₀ = 1 := by
    rw [← h4]
    have hz : S.proj v (S'.mapH S l.le x) = 1 := by rw [hx, map_one]
    rw [e, map_prod, map_prod, ← Finset.prod_fiberwise Finset.univ pf, Finset.prod_eq_single v] at hz
    · have h6 : S.proj v (∏ u ∈ s, S.loc v.1.place (ed u)) = 1 := by
        rw [map_prod, ← hz]
        exact Finset.prod_congr rfl fun u hu => by rw [hN u, hsv u hu]
      refine S.ext_proj fun z => ?_
      rw [map_one]
      by_cases hz' : z = v
      · rw [hz']; exact h6
      · rw [map_prod]
        exact Finset.prod_eq_one fun u hu => proj_loc_of_ne z (by rw [F.prime_place]; exact Subtype.coe_ne_coe.2 hz')
    · intro z _ hz'
      refine Finset.prod_eq_one fun u hu => ?_
      rw [hN u]
      refine proj_loc_of_ne v ?_
      rw [F.prime_place]
      exact fun k => hz' ((Finset.mem_filter.1 hu).2.symm.trans (Subtype.ext k.symm))
    · exact fun k => (k (Finset.mem_univ _)).elim
  have h7 : S'.loc v.1.place E₀ ∈ V := loc_mem_of_cl hψ l V v.1.place ((Lev.mem_primes _).1 v.2)
    (fun g hg' a ha hfix => by
      have := inv g hg' _ ((Lev.mem_primes _).1 v.2) a ha
      rwa [hfix] at this) hE h5
  rw [← h3] at h7
  have h8 : (∏ u ∈ s, S'.loc u.1.place (c u) / S'.loc v.1.place (ed u)) ∈ V := V.toSubgroup.prod_mem h2
  have := V.mul_mem h8 h7
  rw [Finset.prod_div_distrib] at this
  exact Eq.subst (motive := fun z => z ∈ V.toSubgroup) (div_mul_cancel _ _) this

theorem exists_of_ker (hψ : ψ ∈ S.homs ℤ_[p]) (l : IsLayer ψ n ψ') (h₀ : ψ g₀ = 1)
    (hg : ∀ a ∈ F'.G, (g₀ : 𝔾 p) * a * (g₀ : 𝔾 p)⁻¹ ∈ F'.G) {x : (S.above l.le).H}
    (hx : (S.above l.le).mapH S l.le x = 1) :
    ∃ y, (S.above l.le).levelConjugationHom (S.above l.le) g₀ hg y / y = x := by
  let f := (S.above l.le).levelConjugationHom (S.above l.le) g₀ hg
  let c : (S.above l.le).H →* (S.above l.le).H := f.toMonoidHom / MonoidHom.id _
  have hR : IsClosed (c.range : Set (S.above l.le).H) := by
    rw [MonoidHom.coe_range]
    exact (isCompact_range (show Continuous fun y => f y / y from f.continuous.div' continuous_id)).isClosed
  by_contra hne
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hR.isOpen_compl.preimage (continuous_const_mul x)) (show x * 1 ∉ c.range by
      rw [mul_one]; rintro ⟨y, hy⟩; exact hne ⟨y, hy⟩)
  have hVo : IsOpen ((c.range ⊔ H.toSubgroup : Subgroup _) : Set (S.above l.le).H) :=
    Subgroup.isOpen_mono le_sup_right H.isOpen
  have hx' := ker_mem hψ l h₀ hg ⟨_, hVo⟩ (fun y => Subgroup.mem_sup_left ⟨y, rfl⟩) hx
  obtain ⟨r, hr, z, hz, e⟩ := Subgroup.mem_sup.1 (show x ∈ c.range ⊔ H.toSubgroup from hx')
  refine hH (inv_mem hz : z⁻¹ ∈ H) ?_
  show x * z⁻¹ ∈ c.range
  rw [← e, mul_inv_cancel_right]
  exact hr

omit [Fact p.Prime] in
theorem exists_torsion_exp {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [T2Space G] {x : G}
    (hx : IsOfFinOrder x) : ∃ k : ℕ, x ^ p ^ k = 1 := by
  have := IsFiniteZpModule.isTopologicalGroup (p := p) (G := G)
  let T := CommGroup.torsion G
  have := IsFiniteZpModule.subgroup T (IsFiniteZpModule.isClosed_torsion (G := G) (p := p))
  have : Finite T := IsFiniteZpModule.finite_torsion (p := p)
  have : DiscreteTopology T := inferInstance
  obtain ⟨k, hk⟩ := IsFiniteZpModule.pow_mem (⟨⊥, isOpen_discrete _⟩ : OpenSubgroup T) (⟨x, hx⟩ : T)
  exact ⟨k, congrArg Subtype.val (Subgroup.mem_bot.1 hk)⟩

theorem prime_eq_of_nonsplit (h : IsTwin S ψ ξ) (l : IsLayer ψ n ψ') {a b : Place p} (ha : a ∈ S) (hv : ¬ Van ψ a)
    (e : F.prime a = F.prime b) : F'.prime a = F'.prime b := by
  have hb : F.mover a • a = F.mover b • b := by rw [F.mover_smul, F.mover_smul, e]
  let g : F.G := ⟨(F.mover b)⁻¹ * F.mover a, mul_mem (inv_mem (F.mover_mem b)) (F.mover_mem a)⟩
  obtain ⟨d, hd, hψd, -⟩ := h.onto a ha hv (ψ g) 0
  have hgd : ((g * d⁻¹ : F.G) : 𝔾 p) ∈ F'.G := (l.mem_iff _).2 (by rw [h.hom.1, hom_inv h.hom, hψd, add_neg_cancel]; exact dvd_zero _)
  have : ((g * d⁻¹ : F.G) : 𝔾 p) • a = b := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, Place.mem_D.1 (inv_mem hd)]
    show ((F.mover b)⁻¹ * F.mover a) • a = b
    rw [mul_smul, hb, inv_smul_smul]
  conv_rhs => rw [← this]
  exact (F'.prime_smul hgd).symm

theorem exists_emb_pow_div_mem_closure (h : IsTwin S ψ ξ) (l : IsLayer ψ n ψ') (h₀ : ψ g₀ = 1)
    (hg : ∀ a ∈ F'.G, (g₀ : 𝔾 p) * a * (g₀ : 𝔾 p)⁻¹ ∈ F'.G) {a : (S.above l.le).H}
    (ha : (S.above l.le).mapH S l.le a ∈ torsionUniformiserSubgroup S ψ) (w₀ : Place p) (i : Fin (N + 1)) :
    ∃ (e : ℕ) (y : _), (S.above l.le).emb i (a ^ p ^ e / ((S.above l.le).levelConjugationHom (S.above l.le) g₀ hg y / y)) ∈
      Subgroup.closure (lam _ ψ' w₀ N) := by
  classical
  let S' := S.above l.le
  let Nm := S'.mapH S l.le
  let good : F.Prime → Prop := fun v => v.place.IsDeep F.G ∧ ¬ Van ψ v.place
  have hT : ∀ v : S.primes, ∃ k : ℕ, ¬ good v.1 → S.proj v (Nm a) ^ p ^ k = 1 := fun v => by
    rcases ha v with k | k
    · obtain ⟨j, hj⟩ := exists_torsion_exp k; exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun q => (q ⟨k.1, k.2.1⟩).elim⟩
  choose ev hev using hT
  let e := Finset.univ.sup ev
  have hgood : ∀ v : S.primes, good v.1 → comp S ψ v (Nm a) = 0 := fun v hv => by
    rcases ha v with k | k
    · obtain ⟨j, hj⟩ := exists_torsion_exp k
      have h1 : comp S ψ v (Nm a ^ p ^ j) = 0 := by
        rw [comp_congr v (b := 1) (by rw [map_pow, hj, map_one]), comp_one h.hom]
      rw [comp_pow h.hom] at h1
      exact (mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
    · exact k.2.2
  obtain ⟨c, hc, ea⟩ := S'.exists_prod_loc (a ^ p ^ e)
  have hwS : ∀ u : S'.primes, u.1.place ∈ S := fun u => (show u.1.place ∈ S' from (Lev.mem_primes _).1 u.2)
  let pf : S'.primes → S.primes := fun u => ⟨F.prime u.1.place, S.prime_mem_primes.2 (hwS u)⟩
  let G₁ := Finset.univ.filter fun u => good (pf u).1
  let G₂ := Finset.univ.filter fun u => ¬ good (pf u).1
  have hN : ∀ u, Nm (S'.loc u.1.place (c u)) = S.loc u.1.place (c u) := fun u =>
    S'.levelNormHom_loc S l.le ((Lev.mem_primes _).1 u.2) (hc u).2
  have hsplit : a ^ p ^ e = (∏ u ∈ G₁, S'.loc u.1.place (c u)) * ∏ u ∈ G₂, S'.loc u.1.place (c u) := by
    rw [ea, Finset.prod_filter_mul_prod_filter_not]
  have hx : Nm (∏ u ∈ G₂, S'.loc u.1.place (c u)) = 1 := S.ext_proj fun v => by
    rw [map_one]
    by_cases hv : good v.1
    · rw [map_prod, map_prod]
      refine Finset.prod_eq_one fun u hu => ?_
      rw [hN u]
      exact proj_loc_of_ne v fun k => (Finset.mem_filter.1 hu).2 (show good (F.prime u.1.place) from k ▸ hv)
    · have h1 : S.proj v (Nm (a ^ p ^ e)) = 1 := by
        rw [map_pow, map_pow]
        obtain ⟨j, hj⟩ := pow_dvd_pow p (Finset.le_sup (f := ev) (Finset.mem_univ v))
        rw [hj, pow_mul, hev v hv, one_pow]
      have h2 : S.proj v (Nm (∏ u ∈ G₁, S'.loc u.1.place (c u))) = 1 := by
        rw [map_prod, map_prod]
        refine Finset.prod_eq_one fun u hu => ?_
        rw [hN u]
        exact proj_loc_of_ne v fun k => hv (k ▸ (Finset.mem_filter.1 hu).2)
      rw [hsplit, map_mul, map_mul, h2, one_mul] at h1
      exact h1
  obtain ⟨y, hy⟩ := exists_of_ker h.hom l h₀ hg hx
  refine ⟨e, y, ?_⟩
  rw [hy, hsplit, mul_div_cancel_right, map_prod]
  refine prod_mem fun u hu => Subgroup.subset_closure ?_
  have hgu : good (pf u).1 := (Finset.mem_filter.1 hu).2
  have hd : u.1.place.IsDeep F.G := (deep_place_iff _).1 hgu.1
  have hv : ¬ Van ψ u.1.place := fun k => hgu.2 ((van_place_iff h.hom _).2 k)
  refine ⟨i, u.1.place, ⟨c u, (hc u).2⟩, rfl, hd.mono l.le, fun k => ?_, .inl ?_⟩
  · obtain ⟨g, g1, g2, -⟩ := h.onto _ (hwS u) hv ((p : ℤ_[p]) ^ n) 0
    have hgL : (g : 𝔾 p) ∈ F'.G := (l.mem_iff g).2 (by rw [g2])
    have := l.eq ⟨g, hgL⟩
    rw [k ⟨g, hgL⟩ g1, mul_zero, show res l.le (⟨g, hgL⟩ : F'.G) = g from rfl, g2] at this
    exact pow_ne_zero n (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) this.symm
  · have h1 : comp S ψ (pf u) (Nm (a ^ p ^ e)) = 0 := by rw [map_pow, comp_pow h.hom, hgood _ hgu, mul_zero]
    rw [ea, map_prod, comp_prod h.hom, Fintype.sum_eq_single u fun z hz => by
      rw [hN z]
      refine comp_loc_of_ne h.hom _ (fun k => hz (Subtype.ext ?_)) _
      have := prime_eq_of_nonsplit h l (hwS u) hv k
      rw [F'.prime_place, F'.prime_place] at this
      exact this.symm] at h1
    rw [hN u, show S.loc u.1.place (c u) = S.loc u.1.place ((res l.le ⟨c u, (hc u).2⟩ : F.G) : 𝔾 p) from rfl,
      comp_loc_self h.hom (pf u) rfl (show ((res l.le ⟨c u, (hc u).2⟩ : F.G) : 𝔾 p) ∈ u.1.place.D from (hc u).1), ← l.eq] at h1
    exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))

theorem exists_norm_pow (hψ : ψ ∈ S.homs ℤ_[p]) (l : IsLayer ψ n ψ') (hS' : (S.above l.le).HasSplitArtinAndInjectiveUnits) {a : S.H} (ha : a ∈ S.U) :
    ∃ b ∈ (S.above l.le).U, (S.above l.le).mapH S l.le b = a ^ p ^ n := by
  obtain ⟨c, hc, e⟩ := S.exists_prod_loc a
  have hL : ∀ v, c v ^ p ^ n ∈ F'.G := fun v => pow_mem_layer hψ l ⟨c v, (hc v).2⟩
  let x := ∏ v : S.primes, (S.above l.le).loc v.1.place (c v ^ p ^ n)
  have hx : (S.above l.le).mapH S l.le x = a ^ p ^ n := by
    rw [e, map_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [(S.above l.le).levelNormHom_loc S l.le (show v.1.place ∈ S.above l.le from (Lev.mem_primes S).1 v.2) (hL v)]
    exact loc_pow _ (hc v) _
  have hψn : (fun g => PadicInt.toZModPow n (ψ g)) ∈ S.homs (ZMod (p ^ n)) :=
    ⟨fun g g' => by simp only [hψ.1, map_add], fun g hg => by simp only [hψ.2 g hg, map_zero]⟩
  have hk : ∀ g : F.G, (g : 𝔾 p) ∈ F'.G ↔ PadicInt.toZModPow n (ψ g) = 0 := fun g => by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    exact l.mem_iff g
  obtain ⟨b, hb, e'⟩ := exists_unit_norm l.le hS' hψn hk (x := x) (hx ▸ pow_mem ha _)
  exact ⟨b, hb, e'.trans hx⟩

end ArtinAllFieldsProofs.TorusHomComponents
