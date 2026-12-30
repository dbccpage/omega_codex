import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.B
open Filter IntermediateField ProPGrothendieck.CurveTowers.F Multiplicative
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements IsModelSubfield OrdinarySubgroupMapCondition)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup Kx)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {r : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Y.Q} {l : Lw S}
theorem mem_up_iff₂ (P : FreeLayerGenusOne l) (W : Subgroup P.P) (d : Y.Q) : d ∈ P.up W ↔ ∃ h : d ∈ P.O, P.q ⟨d, h⟩ ∈ W := ⟨by rintro ⟨y, m, rfl⟩; exact ⟨y.2, m⟩, fun ⟨h, m⟩ => ⟨⟨d, h⟩, m, rfl⟩⟩
theorem relIndex_up (P : FreeLayerGenusOne l) (W : Subgroup P.P) : (P.up W).relIndex l.U.toSubgroup = P.O.toSubgroup.relIndex l.U.toSubgroup * W.index := by
  rw [← Subgroup.relIndex_mul_relIndex (P.up W) P.O.toSubgroup _ (Subgroup.map_subtype_le _) P.fe.2.2.2.2.2.2, mul_comm, ← Subgroup.index_comap_of_surjective W P.fe.2.2.1]
  exact congrArg (_ * Subgroup.index ·) (Subgroup.comap_map_eq_self_of_injective Subtype.val_injective _)
theorem K_le_up (P : FreeLayerGenusOne l) (W : Subgroup P.P) : l.K ≤ P.up W := P.fe.2.2.2.1 ▸ Subgroup.map_mono (W.ker_le_comap P.q)
theorem K_le_Kr_zero : l.K ≤ l.CuspPowerSubgroup 0 0 := Kx_le_of_dvd l.x (Fin.cases dvd_rfl (Fin.cases dvd_rfl fun m => by simp))
theorem layer_subgroup_le : l.K ≤ l.N := Kx_le_of_dvd l.x (Fin.cases dvd_rfl (Fin.cases (dvd_zero _) fun _ => dvd_rfl))
theorem Kl_N_tau : ClassKillsSubgroup l.N l.τ := Kl_Kx_of_pow_eq_one l.x l.cl.1 (Fin.cases (by simp) (Fin.cases (by rw [map_pow]; exact (congrArg (· ^ _) l.cl.2.2.2.1).trans (one_pow _)) fun m => by
  obtain ⟨d, e, h, -⟩ := l.cl.2.2.2.2.2.2 (l.G m.succ).1 (l.G m.succ).2
  rw [map_pow, Subtype.ext ((l.cs.1 m).trans e.symm), h, one_pow]))
theorem Oz_mono {Z : L.Su p} {T : L.LocalGaloisTower (Qb p) Z.Q} {v D ζ} {O : Subgroup Z.Q} {e : O →* Multiplicative ℤ_[p]} {N B} {R R' : O → O → Prop} (h : ∀ a b, R a b → R' a b) (o : L.HasLocalZeroOrbit T v D ζ e N B R) : L.HasLocalZeroOrbit T v D ζ e N B R' :=
  let ⟨c, W, s, z, k⟩ := o
  ⟨c, W, s, z, fun i => ⟨(k i).1, fun j => ⟨((k i).2 j).1, fun n => let ⟨σ, a, b, κ, d, f⟩ := ((k i).2 j).2 n; ⟨σ, a, b, κ, d, h _ _ f⟩⟩⟩⟩
theorem exists_addSubgroup_mem_iff_Gl {G G' : Type} [Group G] (K H : Subgroup Y.Q) (h : K ≤ H) (i : G → Y.Q) (π : G → G') : ∃ 𝓖 : AddSubgroup (G' → ℤ_[p]), ∀ F, F ∈ 𝓖 ↔ ∃ E, IsClassKillingSubgroup K H E ∧ ∀ d, i d ∈ H → F (π d) = E (i d) :=
  ⟨⟨⟨⟨{F | ∃ E, IsClassKillingSubgroup K H E ∧ ∀ d, i d ∈ H → F (π d) = E (i d)}, fun ⟨E, a, b⟩ ⟨E', a', b'⟩ => ⟨E + E', ⟨h, ⟨a.2.1.1.add a'.2.1.1, fun x m y o => by
      simp only [Pi.add_apply, a.2.1.2 x m y o, a'.2.1.2 x m y o]; ring⟩, fun d m => by simp [a.2.2 d m, a'.2.2 d m]⟩, fun d m => by simp [b d m, b' d m]⟩⟩,
    0, ⟨h, ⟨continuousOn_const, by simp⟩, by simp⟩, by simp⟩, fun ⟨E, a, b⟩ => ⟨-E, ⟨h, ⟨a.2.1.1.neg, fun x m y o => by simp only [Pi.neg_apply, a.2.1.2 x m y o]; ring⟩, fun d m => by simp [a.2.2 d m]⟩,
      fun d m => by simp [b d m]⟩⟩, fun _ => Iff.rfl⟩
end
set_option maxHeartbeats 600000 in
theorem bridge_of_genusOne_layer_lemmas (lu : K.SmoothLayersFormModPower) (lt : GenusOneLocalTowerLemma) (fl : GenusOneLayerLemma) (ph : TameMapLemma) (gq : GenusOneLayerStatement) (g9 : G9) (k1 : K1) (b1 : B1) (b3 : B3) (cd : L.GenusOneCoreLemma) : GenusOneConnectingLemma := by
  intro p hp Y T N md r S mk
  obtain ⟨e, e0, ph⟩ := ph p Y T N md
  refine ⟨e, e0, ?_⟩
  rintro l ⟨v, D, ζ, ϱ, X, n, na, vc, hζ, sm, co, ⟨ra, dx, vx, r1, r2, r3, iv, u, lu'⟩, mq, H₀, e₀, c₀, ξ, g, A, C, hd, kl, c1, c2, ld, lx, cnt⟩
  obtain ⟨⟨I₀, i1, i2, kv⟩, -, ly, -⟩ := lu p Y T v D ζ _ X na vc hζ sm
  obtain ⟨I, hI'⟩ : ∃ I, I = I₀ ⊓ l.U.toSubgroup := ⟨_, rfl⟩
  have hI : (I : Set Y.Q) = DistinguishedElements T v ∩ l.U := by rw [hI', ← i1]; rfl
  have IU : I ≤ l.U.toSubgroup := hI' ▸ inf_le_right
  have ra' : l.GenusOneRamificationCondition I := fun x m => (ra x m).imp fun d o => ⟨hI.ge ⟨o.1, (inv_mem_iff (H := l.U.toSubgroup)).1 ((mul_mem_cancel_right (Subgroup.map_subtype_le _ m)).1 (lt_le _ _ o.2))⟩, o.2⟩
  obtain ⟨P, pH, zi⟩ := gq p Y r S l I H₀ ra' hd
  refine ⟨P, fun W rd => ?_⟩
  obtain ⟨rad, g9⟩ := g9 p Y r S l I P W _ ra' (hI' ▸ i2.inter l.U.isClosed) IU zi rd rfl
  have fl := fl p Y T N md r S mk
  obtain ⟨ex, lt⟩ := lt p Y T v D ζ _ X na vc hζ sm r S l N I rfl md fl hI dx
  obtain ⟨c, nn⟩ := ex fun i => n * p ^ A * i / p ^ C
  obtain ⟨inn, fm, lt⟩ := lt c
  obtain ⟨q1, q2, q3, q4, -⟩ := c.ok
  have PU := P.fe.2.2.2.2.2.2
  let H : OpenSubgroup Y.Q := ⟨P.up W.toSubgroup, P.O.isOpen.isOpenMap_subtype_val _ (W.isOpen.preimage P.fe.2.1)⟩
  have HP : H ≤ P.O := Subgroup.map_subtype_le _
  let V : ℕ → OpenSubgroup Y.Q := fun k => ⟨CharacterLevelSubgroup₂ l.τ k, isOpen_Lk l.cl.1 k⟩
  let V₁ : OpenSubgroup Y.Q := ⟨CharacterLevelSubgroup₂ l.s 1, isOpen_Lk l.cl.2.1 1⟩
  have VU : ∀ k, V k ≤ l.U := fun k => Subgroup.map_subtype_le _
  have IV : ∀ d : I, d.1 ∈ CharacterLevelSubgroup₂ l.s 1 := fun d => iv (hI.le d.2)
  have kt : ClassKillsSubgroup l.K l.τ := ⟨lt_le _ _, l.cl.1, fun d m => Kl_N_tau.2.2 d (layer_subgroup_le m)⟩
  have KV : ∀ k, l.K ≤ CharacterLevelSubgroup₂ l.τ k := fun k d m => (mem_Lk_iff _ _ _).2 ⟨kt.1 m, by rw [kt.2.2 _ m]; exact dvd_zero _⟩
  have ke : ∀ d, c.π d = 1 → d.1 ∈ l.K := fun d e => lt_gal (T := T) (lt_cl _ _) fun z m => by
    obtain ⟨a, rfl⟩ : ∃ a, c.ι a = z := q3.ge m
    rw [← (q4 a).1, e, map_one, RingAut.one_apply]
  have mO : ∀ J : Subgroup Y.Q, l.K ≤ J → ∀ d, c.π d ∈ (J.subgroupOf I).map c.π ↔ d.1 ∈ J := fun J k d => by rw [← Subgroup.mem_comap, Subgroup.comap_map_eq_self (f := c.π) (H := J.subgroupOf I) fun d o => k (ke d o)]; rfl
  have eO : ∀ (J : Subgroup Y.Q) O, l.K ≤ J → (∀ d, c.π d ∈ O ↔ d.1 ∈ J) → O = (J.subgroupOf I).map c.π := fun J O k h => SetLike.ext (q2.forall.2 fun d => (h d).trans (mO J k d).symm)
  have nr : ∀ {O : Subgroup c.Y'.Q} {e' : O →* Multiplicative ℤ_[p]} {a ξ ρ}, (∃ ξ', v (c.ι ξ' - ξ) < ρ ∧ L.IsLocalLeadApproximation c.T' c.v' c.D' ζ e' ξ' ρ) → c.ι a = ξ → L.IsLocalLeadApproximation c.T' c.v' c.D' ζ e' a ρ := by
    rintro O e' a _ ρ ⟨ξ', h, k⟩ rfl
    refine ⟨k.1, k.2.mono fun m o y ky => ?_⟩
    rw [← sub_add_sub_cancel _ ξ', (q4 _).2.1, map_add]
    exact (na _ _).trans_lt (max_lt ((q4 _).2.1 ▸ o y ky) (by rwa [map_sub]))
  let dn : (Y.Q → ℤ_[p]) → c.Y'.Q → ℤ_[p] := fun E d => E (Function.surjInv q2 d).1
  have tr : ∀ (J : OpenSubgroup Y.Q) E O, J ≤ l.U → IsClassKillingSubgroup l.K J E → (∀ d, c.π d ∈ O ↔ d.1 ∈ J) → L.LocalSubgroupMapCondition O (dn E) ∧ (∀ d : I, d.1 ∈ J → dn E (c.π d) = E d) ∧
      ∀ (f : J.toSubgroup →* Multiplicative ℤ_[p]) ξ ρ, (∀ d, (f d).toAdd = E d) → IsLeadApproximation T v D ζ f ξ ρ → ∃ f' : O →* Multiplicative ℤ_[p], (∀ d, (f' d).toAdd = dn E d) ∧ ∃ ξ', v (c.ι ξ' - ξ) < ρ ∧ L.IsLocalLeadApproximation c.T' c.v' c.D' ζ f' ξ' ρ := fun J E O j gl h => by
    obtain ⟨f, cf, hf⟩ := exists_continuous_monoidHom_of_additiveOn gl.2.1
    obtain ⟨-, -, f', cf', a, -, b⟩ := lt J f O j ⟨gl.1, cf, fun d m => toAdd.injective ((hf d).trans (gl.2.2 _ m))⟩ (eO _ O gl.1 h)
    have s := Function.surjInv_eq q2
    have k : ∀ d, (f' d).toAdd = dn E d := fun d => by rw [a _ d ⟨_, (h _).1 ((s d).symm ▸ d.2)⟩ (s d).symm rfl, hf]
    refine ⟨additiveOn_of_continuous_monoidHom cf' k, fun d m => ?_, fun f₁ ξ ρ o ld => ⟨f', k, b ξ ρ ((MonoidHom.ext fun d => toAdd.injective ((o d).trans (hf d).symm) : f₁ = f) ▸ ld)⟩⟩
    rw [← k ⟨_, (h d).2 m⟩, a d _ ⟨_, m⟩ rfl rfl, hf]
  obtain ⟨X', xt, hX⟩ : X ∈ (fx (Qb p) c.T'.af ⊤).map c.ι := fm ▸ (tower_mem_fixedField_iff T _ _).2 fun d m => (tower_mem_fixedField_iff T _ _).1 sm.1.1 d (sup_le IU kt.1 m)
  replace hX : c.ι X' = X := hX
  have pn : ¬ p ∣ n := hp.out.coprime_iff_not_dvd.1 co.coprime_mul_right_right.symm
  obtain ⟨sm', Wd, cz, ds⟩ := b1 p Y T v D ζ _ X na vc hζ sm r S l N I rfl md fl hI dx c X' n hX mq (fun g x b h => ph n g x b (co.mul_right h)) pn
  have dx' : c.D' X' = 1 := c.ι.injective (((q4 _).2.2.trans (hX ▸ dx)).trans (map_one c.ι).symm)
  obtain ⟨-, -, t', -, ht', kt', lt'⟩ := lt l.U l.τ ⊤ le_rfl kt (eO _ _ kt.1 fun d => iff_of_true trivial (IU d.2))
  obtain ⟨τ, rfl⟩ : ∃ τ : c.Y'.Q →* _, t' = τ.comp (⊤ : Subgroup _).subtype := ⟨t'.comp Subgroup.topEquiv.symm.toMonoidHom, MonoidHom.ext fun _ => rfl⟩
  have hτ : ∀ d : I, τ (c.π d) = l.τ ⟨d, IU d.2⟩ := fun d => ht' d ⟨_, trivial⟩ _ rfl rfl
  have ok : ∀ k (d : I), c.π d ∈ L.CyclicTowerLevel₂ τ k ↔ d.1 ∈ CharacterLevelSubgroup₂ l.τ k := fun k d => Ideal.mem_span_singleton.trans (by
    rw [mem_Lk_iff]; exact ⟨fun h => ⟨_, hτ d ▸ h⟩, fun ⟨_, h⟩ => (hτ d).symm ▸ h⟩)
  obtain ⟨t₀, tI, tN⟩ := ra' (l.x 0) ((mem_Lk_iff _ _ _).2 ⟨(l.x 0).2, by rw [show l.s ⟨_, _⟩ = 1 from l.cl.2.2.2.2.1]; exact dvd_zero _⟩)
  let t : I := ⟨t₀, tI⟩
  have t1 : l.τ ⟨t, IU tI⟩ = ofAdd 1 := by
    have := Kl_N_tau.2.2 ((⟨t, IU tI⟩ : l.U.toSubgroup)⁻¹ * l.x 0) tN
    rwa [map_mul, map_inv, inv_mul_eq_one, l.cl.2.2.1] at this
  obtain ⟨E, w, rs, hk⟩ := k1 p Y r S l u _ t1 (IV t)
  have trE := fun k => tr (V k ⊓ V₁) (E k) (L.CyclicTowerLevel₂ τ k) (inf_le_left.trans (VU k)) (isClassKillingSubgroup_mono (hk k).1 K_le_Kr_zero le_rfl (K_le_Kr_zero.trans (hk k).1.1)) fun d => (ok k d).trans (and_iff_left (IV d)).symm
  have gw := fun k => isClassKillingSubgroup_mono (hk k).2.1 K_le_Kr_zero le_rfl (KV k)
  have trW := fun k => tr (V k) (w k) (L.CyclicTowerLevel₂ τ k) (VU k) (gw k) (ok k)
  have cp : ∀ (a : ℕ) F (d : I), (L.cj (c.π t) ^ a) F (c.π d) = F (c.π ((t ^ a)⁻¹ * d * t ^ a)) := fun a F d => by rw [conj_action_pow_apply, map_mul, map_mul, map_inv, map_pow]
  have cv : ∀ k (a : ℕ) {d}, d ∈ CharacterLevelSubgroup₂ l.τ k → (t₀ ^ a)⁻¹ * d * t₀ ^ a ∈ CharacterLevelSubgroup₂ l.τ k := fun k a _ => conj_mem_characterLevelSubgroup _ _ (pow_mem (IU tI) a)
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.out.one_lt
  have pi : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (one_pos.trans p1)
  have r0 : 0 < ‖ϱ 0‖ := norm_pos_iff.2 fun o => by rw [o, norm_zero, zero_pow (pow_ne_zero 2 hp.out.ne_zero)] at r2; exact r2.not_gt pi
  have r4 : (p : ℝ)⁻¹ < ‖ϱ 0‖ := r2.trans_lt (pow_lt_self_of_lt_one₀ r0 r1 (Nat.one_lt_pow two_ne_zero hp.out.one_lt))
  have r5 : ∀ k, ‖ϱ k‖ ^ p ^ k = ‖ϱ 0‖ := fun k => by
    induction k with
    | zero => simp
    | succ k i => rw [pow_succ', pow_mul, ← norm_pow, (r3 k).1, i]
  have ky : ∀ k, ∃ y, L.Km c.T' ζ (τ.comp (⊤ : Subgroup _).subtype) k y ∧ c.v' (y ^ p ^ k - 1 - ϱ 0 • X') < ‖ϱ 0‖ ∧ c.v' (y - 1) ≤ ‖ϱ k‖ := fun k => by
    obtain ⟨y, a, b⟩ := (r3 k).2
    obtain ⟨y, rfl, a'⟩ := kt' k y a
    refine ⟨y, a', by rwa [(q4 _).2.1, map_sub c.ι, map_sub c.ι, map_pow c.ι, map_one c.ι, map_smul c.ι, hX], ?_⟩
    rw [(q4 _).2.1, map_sub, map_one]
    refine abv_sub_one_le_of_abv_pow_pow_sub_one_le (p := p) (k := k) na (norm_nonneg _) (r5 k ▸ r1.le) (by rw [r5, abv_p_eq_inv vc]; exact r4.le) ?_
    rw [r5, ← sub_add_cancel (_ - 1) (ϱ 0 • X)]
    exact (na _ _).trans (max_le b.le (by rw [Algebra.smul_def, map_mul, vc, vx, mul_one]))
  have KH : l.K ≤ H := K_le_up P _
  have HU := HP.trans PU
  have HH : H.toSubgroup ≤ H₀.toSubgroup := HP.trans pH
  have c0 : 0 < ‖c₀‖ := norm_pos_iff.2 fun o => by rw [o, norm_zero, zero_pow (by norm_num)] at c2; exact c2.not_gt pi
  let e₁ := e₀.comp (Subgroup.inclusion HH)
  have ld₁ : IsLeadApproximation T v D ζ e₁ _ _ := (ly H₀ hd.2.2).1.elim fun _ s => leadApproximation_comp_inclusion na vc lu hζ HH s c0 ld
  let E₀ : Y.Q → ℤ_[p] := Function.extend Subtype.val (fun d => (e₁ d).toAdd) 0
  have h₀ : ∀ d, (e₁ d).toAdd = E₀ d := fun d => (Subtype.val_injective.extend_apply (fun d => (e₁ d).toAdd) 0 d).symm
  have g₀ : IsClassKillingSubgroup l.K H E₀ := ⟨KH, additiveOn_of_continuous_monoidHom ld₁.1 h₀, fun d m => (h₀ ⟨d, KH m⟩).symm.trans (congrArg toAdd (kl.2.2 _ m))⟩
  have oi : ∀ J : OpenSubgroup Y.Q, J ≤ l.U → l.K ≤ J → IsOpen (((J.toSubgroup.subgroupOf I).map c.π : Subgroup _) : Set c.Y'.Q) ∧ ((J.toSubgroup.subgroupOf I).map c.π).index = J.toSubgroup.relIndex I :=
    fun J j k => (lt J 1 _ j ⟨k, continuous_const, fun _ _ => rfl⟩ rfl).imp_right And.left
  let H' : OpenSubgroup c.Y'.Q := ⟨_, (oi H HU KH).1⟩
  have mH : ∀ d, c.π d ∈ H'.toSubgroup ↔ d.1 ∈ H := mO _ KH
  have mb : ∀ b d, c.π d ∈ H'.toSubgroup ⊓ L.CyclicTowerLevel₂ τ b ↔ d.1 ∈ H ⊓ V b := fun b d => and_congr (mH d) (ok b d)
  choose 𝓖 h𝓖 using fun k => exists_addSubgroup_mem_iff_Gl (p := p) l.K (H.toSubgroup ⊓ CharacterLevelSubgroup₂ l.τ k) (le_inf KH (KV k)) (Subtype.val : I → _) c.π
  obtain ⟨-, z₀, z₁⟩ := tr H E₀ _ HU g₀ mH
  obtain ⟨f₀, hf₀, ξ', x1, x2⟩ := z₁ e₁ _ _ h₀ ld₁
  have ct : ∀ O ≤ H', c.Y'.nn O.toSubgroup * p ^ C = n * p ^ A * O.toSubgroup.index := fun O o => by
    obtain ⟨k, -, -, k0, hk⟩ := (P.rk W.toOpenSubgroup).1
    obtain ⟨m, hm⟩ := Subgroup.index_dvd_of_le (show O.toSubgroup ≤ H'.toSubgroup from o)
    obtain ⟨j, hj⟩ := c.Y'.pro O
    have m0 : m ≠ 0 := fun z => pow_ne_zero j hp.out.ne_zero (by rw [← hj, hm, z, mul_zero])
    rw [(oi H HU KH).2, relIndex_eq_of_le_of_forall_exists_mul_inv_mem IU fun x y => (rad 0 x y).imp fun _ z => ⟨z.1, z.2.1⟩, relIndex_up] at hm
    have : n * p ^ A * O.toSubgroup.index = (k + 1) * m * p ^ C := Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos l.a) (by
      rw [mul_right_comm, cnt, hm, mul_right_comm, ← mul_assoc, ← hk]; ring)
    rw [nn, this, Nat.mul_div_cancel _ (pow_pos hp.out.pos C), max_eq_right (by nlinarith [Nat.pos_of_ne_zero m0, Nat.pos_of_ne_zero k0])]
  obtain ⟨b, G, hG, l', hl, oz⟩ := cd p c.Y' c.T' c.v' c.D' X' ζ ⊤ (fun a b => by simp only [(q4 _).2.1, map_add]; exact na _ _) (fun a => by rw [(q4 _).2.1, AlgHom.commutes, vc]) sm' dx'
    (q2.forall.2 fun d a => by rw [(q4 _).2.1, (q4 _).2.1, (q4 a).1, kv d (hI'.le d.2).1]) inn hζ ϱ τ (c.π t) _ r1.le r2 (fun k => ⟨(r3 k).1, (ky k).imp fun _ o => ⟨o.1, o.2.2⟩⟩) (dx' ▸ one_mem _) (dx' ▸ c.v'.map_one)
    ((r3 1).2.elim fun y o => nr (lt' _ _ (leadApproximation_algebraMap_of_kummerRoot na vc lu hζ sm dx l.cl.1 r1 r4 o.1 o.2)) (by rw [dx', map_smul, map_one, Algebra.algebraMap_eq_smul_one])) ((hτ t).trans t1) X' (fun k => dn (E k)) (fun k => dn (w k)) rfl
    ⟨r1, xt, by rw [(q4 _).2.1, hX, vx], fun k => (ky k).imp fun _ o => ⟨o.1, o.2.1⟩, fun k => ⟨(trE k).1, q2.forall.2 fun d m => by
        have m' := (ok _ d).1 m
        have m'' : d.1 ∈ CharacterLevelSubgroup₂ l.τ k := (mem_Lk_iff _ _ _).2 (((mem_Lk_iff _ _ _).1 m').imp fun _ => (pow_dvd_pow _ k.le_succ).trans)
        beta_reduce
        rw [(trE k).2.1 d ⟨m'', IV d⟩, ((hk k).2.2 d (IV d)).2 m']
        exact Finset.sum_congr rfl fun i _ => by rw [cp, (trE _).2.1 _ ⟨cv _ _ m', IV _⟩]; rfl⟩, by
        obtain ⟨f, -, hf⟩ := exists_continuous_monoidHom_of_additiveOn rs.1.2.1
        obtain ⟨f', a, b⟩ := (tr V₁ (E 0) (L.CyclicTowerLevel₂ τ 0) (Subgroup.map_subtype_le _) (isClassKillingSubgroup_mono rs.1 K_le_Kr_zero le_rfl (K_le_Kr_zero.trans rs.1.1)) fun d =>
          iff_of_true (Ideal.mem_span_singleton.2 (by simp)) (IV d)).2.2 f _ _ hf (lu' f _ rs hf)
        exact ⟨f', a, nr b (by rw [dx', one_div, map_inv₀, hX])⟩, fun k => ⟨(trW k).1, q2.forall.2 fun d m => by
        have m' := (ok _ d).1 m
        beta_reduce
        rw [LinearMap.sub_apply, Pi.sub_apply, Module.End.one_apply, ← pow_one (L.cj _), cp, (trW k).2.1 d m', (trE k).2.1 d ⟨m', IV d⟩, (trE k).2.1 _ ⟨cv _ _ m', IV _⟩, pow_one]
        exact ((hk k).2.2 d (IV d)).1 m'⟩⟩
    c.Γ (Qb p)⟮X'⟯ Wd c₀ H' (dn E₀) n A C 𝓖 ⟨pn, c1, c2, c₀⁻¹ • ξ', g, ⟨f₀, hf₀, by rwa [smul_inv_smul₀ (norm_pos_iff.1 c0), dx', mul_one]⟩, by
      have a : v (c₀⁻¹ • c.ι ξ' - ξ) < 1 := by
        rwa [← inv_smul_smul₀ (norm_pos_iff.1 c0) ξ, ← smul_sub, Algebra.smul_def, map_mul, vc, norm_inv, inv_mul_lt_iff₀ c0, mul_one]
      have b : v ξ ≤ 1 := by
        have := et_int na (v.map_sub _ _ ▸ lx) (show v ((X ^ n - 1) ^ p ^ A) ≤ 1 by
          rw [map_pow, sub_eq_add_neg]; exact pow_le_one₀ (v.nonneg _) ((na _ _).trans (by simp [vx])))
        rwa [map_mul, map_pow, map_pow, vx, one_pow, mul_one, pow_le_one_iff_of_nonneg (v.nonneg _) (pow_ne_zero _ hp.out.ne_zero)] at this
      have d := abv_pow_sub_pow_lt_one na (et_int na (v.map_sub _ _ ▸ a) b) b a (p ^ C)
      simp only [(q4 _).2.1, map_sub c.ι, map_mul c.ι, map_pow c.ι, map_one c.ι, map_smul c.ι, hX]
      rw [← sub_add_sub_cancel _ (ξ ^ p ^ C * X ^ g), ← sub_mul]
      exact (na _ _).trans_lt (max_lt (by rwa [map_mul, map_pow, vx, one_pow, mul_one]) lx)⟩ cz
    (fun ω h => ⟨sub_mem (mem_adjoin_simple_self _ X') (IntermediateField.algebraMap_mem _ ω), ds ω h⟩)
    (fun i j h F m => ((h𝓖 i F).1 m).elim fun E o => have : H.toSubgroup ⊓ CharacterLevelSubgroup₂ l.τ j ≤ H.toSubgroup ⊓ CharacterLevelSubgroup₂ l.τ i := inf_le_inf_left _ fun d m => (mem_Lk_iff _ _ _).2 (((mem_Lk_iff _ _ _).1 m).imp fun _ => (pow_dvd_pow _ h).trans)
      (h𝓖 j F).2 ⟨E, isClassKillingSubgroup_mono o.1 le_rfl this (le_inf KH (KV j)), fun d m => o.2 d (this m)⟩)
    ((h𝓖 0 _).2 ⟨E₀, isClassKillingSubgroup_mono g₀ le_rfl inf_le_left (le_inf KH (KV 0)), fun d m => z₀ d m.1⟩)
    (fun k a => (h𝓖 k _).2 ⟨fun d => w k ((t₀ ^ a)⁻¹ * d * t₀ ^ a), ⟨le_inf KH (KV k), ⟨(gw k).2.1.1.comp (Continuous.continuousOn (by fun_prop)) fun d m => cv k a m.2, fun x m y o => by
      exact (congrArg _ (by group)).trans ((gw k).2.1.2 _ (cv k a m.2) _ (cv k a o.2))⟩, fun d m => (gw k).2.2 _ (by have := conj_mem_normal_closure_powers _ _ (inv_mem (pow_mem (IU tI) a)) m; rwa [inv_inv] at this)⟩,
      fun d m => (cp ..).trans ((trW k).2.1 _ (cv k a m.2))⟩)
    (q2.forall.2 fun γ m h => by
      obtain ⟨k, F, a, ⟨aI, a', a1, rfl⟩, gl, nc, ne⟩ := g9 _ rfl γ ⟨γ.2, ⟨_, IU γ.2⟩, (hτ γ).symm.trans h, rfl⟩ (mt (mH γ).2 m)
      obtain ⟨y1, y2, -⟩ := tr (H ⊓ V k) F _ (inf_le_left.trans HU) gl (mb k)
      have av : a'.1 ∈ CharacterLevelSubgroup₂ l.τ k := (mem_Lk_iff _ _ _).2 ⟨a'.2, by rw [show l.τ ⟨_, _⟩ = 1 from a1]; exact dvd_zero _⟩
      refine ⟨k, dn F, (h𝓖 k _).2 ⟨F, gl, y2⟩, c.π ⟨_, aI⟩, q2.forall.2 fun d => ?_, y1, (hτ _).trans a1, ?_⟩
      · rw [← map_inv, ← map_mul, ← map_mul]
        exact (mH _).2 (nc d (IU d.2))
      · rwa [← map_inv, ← map_mul, ← map_mul, y2 _ ⟨nc γ (IU γ.2), by have := conj_mem_characterLevelSubgroup _ _ (inv_mem (IU γ.2)) av; rwa [inv_inv] at this⟩, y2 _ ⟨by have := nc 1 (one_mem _); rwa [one_mul, inv_one, mul_one] at this, av⟩]) ct
  have : CompactSpace P.O.toSubgroup := isCompact_iff_compactSpace.1 P.O.isClosed.isCompact
  have kq : P.q.ker ≤ (CharacterLevelSubgroup₂ l.τ b).subgroupOf P.O.toSubgroup := fun d m => KV b (P.fe.2.2.2.1.le ⟨d, m, rfl⟩)
  let O : OpenSubgroup P.P := W.toOpenSubgroup ⊓ ⟨_, CurveTowers.A.P.isOpen_map_of_ker_le P.fe.2.1 P.fe.2.2.1 ((V b).comap P.O.toSubgroup.subtype continuous_subtype_val) kq⟩
  have up : P.up O.toSubgroup = H.toSubgroup ⊓ CharacterLevelSubgroup₂ l.τ b := SetLike.ext fun d => by
    rw [mem_up_iff₂]
    exact ⟨fun ⟨h, m⟩ => ⟨(mem_up_iff₂ P _ d).2 ⟨h, m.1⟩, (Subgroup.comap_map_eq_self kq).le m.2⟩, fun m => ((mem_up_iff₂ P _ d).1 m.1).imp fun h o => ⟨o, ⟨d, h⟩, m.2, rfl⟩⟩
  have eb := eO (H.toSubgroup ⊓ CharacterLevelSubgroup₂ l.τ b) _ (le_inf KH (KV b)) (mb b)
  have ob := oi (H ⊓ V b) (inf_le_left.trans HU) (le_inf KH (KV b))
  have mL : ∀ G ∈ 𝓖 b, ∀ f : ↥(H'.toSubgroup ⊓ L.CyclicTowerLevel₂ τ b) →* Multiplicative ℤ_[p], (∀ d, (f d).toAdd = G d) →
      ∃ E : Y.Q → ℤ_[p], IsClassKillingSubgroup l.K (P.up O.toSubgroup) E ∧ ∀ (d : I) (d' : ↥(H'.toSubgroup ⊓ L.CyclicTowerLevel₂ τ b)), d' = c.π d → (f d').toAdd = E d := fun G m f h =>
    ((h𝓖 b G).1 m).imp fun E o => ⟨up ▸ o.1, fun d d' k => by rw [h, k, o.2 d ((mb b d).1 (k ▸ d'.2))]⟩
  refine ⟨O, inf_le_left, b3 p Y T v D ζ _ X na vc hζ sm r S l N I rfl md fl hI dx c X' P O _ _ hX sm' (by rw [up]; exact eb) ?_ (fun _ => Set.mem_ofPred) l' (mL G hG l' hl) (Oz_mono ?_ oz)⟩
  · have := ct ⟨H'.toSubgroup ⊓ L.CyclicTowerLevel₂ τ b, by have := ob.1; rwa [show (H ⊓ V b).toSubgroup = H.toSubgroup ⊓ CharacterLevelSubgroup₂ l.τ b from rfl, ← eb] at this⟩ fun _ m => m.1
    refine Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos C) ?_
    rw [mul_right_comm, this, mul_right_comm, cnt, mul_right_comm, up, ← relIndex_eq_of_le_of_forall_exists_mul_inv_mem IU (rad b)]
    exact congrArg (_ * · * _) ((congrArg Subgroup.index eb).trans ob.2)
  · rintro x y ⟨G, m, a, ne⟩
    obtain ⟨f, -, hf⟩ := exists_continuous_monoidHom_of_additiveOn a
    exact ⟨f, mL G m f hf, fun o => ne (by rw [← hf, ← hf, o])⟩
end ProPGrothendieck.CurveTowers.T.B
