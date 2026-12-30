import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.LocalIdentities
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.FirstNonCuspidalPower
variable {F : Type} [Field F] [NumberField F]

theorem hom_sing (h : SatakeFamilyIdentities₂ F) (a : Fam F) (c : Pl F → ℂ) : hom a (sing c) = tw c⁻¹ a := by
  rw [h.homE, h.dualS, h.comm, ← h.twE]

theorem pole_iff (uq : ∀ (x : Fam F) m m', Pole x m → Pole x m' → m = m') (P : Pairing F) {a b : Fam F}
    (ha : Aut a) (hb : Aut b) : Pole (hom a b) 0 ↔ homPoleOrder a b = 0 :=
  ⟨fun h => uq _ _ _ (P.pole a b ha hb) h, fun h => h ▸ P.pole a b ha hb⟩

theorem selfTwist_unit_mul_iff {R : Type} [CommRing R] (B : Based R) {u w x : R} (huw : u * w = 1) : B.Stw (u * x) ↔ B.Stw x := by
  constructor
  · rintro ⟨η, a, b, e⟩
    exact ⟨η, a, b, by linear_combination w * e - (η * x - x) * huw⟩
  · rintro ⟨η, a, b, e⟩
    exact ⟨η, a, b, by linear_combination u * e⟩

variable {R : Type} [CommRing R] {M : Model F R}

theorem ip_pow_eq_zero_iff_pole_tw_zero (hk : CuspidalityInputs) (D : BasedRingDictionary M) {c : Pl F → ℂ} (hc : IsUnitaryHeckeCharacter₂ c) {x : Fam F} (hx : IsTemperedAutomorphic x) (j : ℕ) :
    M.B.ip (M.g x) (M.g (sing c) ^ j) = 0 ↔ Pole (tw (c⁻¹ ^ j) x) 0 := by
  have hcj : IsUnitaryHeckeCharacter₂ (c ^ j) := ((hk.dec F).chr c hc).2.2.2 j
  have hs : IsTemperedAutomorphic (sing (c ^ j)) := (D.chrT _ hcj).1
  rw [← D.chrP c j hc, M.ip _ _ hx hs, inv_pow, ← hom_sing (hk.l0 F), pole_iff (hk.poleOrderCalculus₂ F).1 (hk.pr F) hx.1 hs.1]
  exact_mod_cast Iff.rfl

theorem inv_one (hk : CuspidalityInputs) (D : BasedRingDictionary M) {c : Pl F → ℂ} (hc : IsUnitaryHeckeCharacter₂ c) : M.g (sing c⁻¹) * M.g (sing c) = 1 := by
  have hi : IsUnitaryHeckeCharacter₂ c⁻¹ := ((hk.dec F).chr c hc).2.1
  rw [← D.chrM _ _ hi hc, D.chr1 _ (((hk.dec F).chr _ hi).2.2.1 c hc)]
  filter_upwards [(hk.dec F).nz _ ((hk.dec F).ofCusp _ hc)] with v hv
  have : c v ≠ 0 := fun h => hv.1 (by simp [h])
  simp [this]

theorem selfTwist_ad_iff_selfTwist_sym_two (hk : CuspidalityInputs) (D : BasedRingDictionary M) {α β : Pl F → ℂ} (hcu : IsCuspidalFamily (two α β)) (ht : IsTemperedFamily₂ (two α β))
    (hc : IsUnitaryHeckeCharacter₂ (α * β)) (h2 : IsTemperedAutomorphic (sym α β 2)) :
    SelfTw (ad (two α β)) ↔ M.B.Stw (M.g (sym α β 2)) := by
  have hnz : ∀ᶠ v in cofinite, 0 ∉ two α β v := by
    filter_upwards [(hk.dec F).nz _ ((hk.dec F).ofCusp _ hcu)] with v hv using hv.1
  have hi : IsUnitaryHeckeCharacter₂ (α * β)⁻¹ := ((hk.dec F).chr _ hc).2.1
  have hta := (D.adj _ hcu ht).1
  have ht' := (D.chrT _ hi).2 _ h2
  have e : M.g (ad (two α β)) = M.g (sing (α * β)⁻¹) * M.g (sym α β 2) := by
    rw [← ht'.2]
    exact (M.inj _ _ hta ht'.1).2 ((hk.l3 F).adj α β hnz).1
  rw [← D.stw _ hta, e, selfTwist_unit_mul_iff _ (inv_one hk D hc)]

theorem ico_fwd (hk : CuspidalityInputs) (tr : TransfersOverField F) (D : BasedRingDictionary M) {α β : Pl F → ℂ} (hc : IsUnitaryHeckeCharacter₂ (α * β)) (ht : IsTemperedAutomorphic (two α β))
    (h5 : IsTemperedAutomorphic (sym α β 5)) {b : Fam F} (hb : IsCuspidalFamily b) (hcard : ∀ v, (b v).card = 2)
    (hi : Iso (sym α β 5) (tw ((α * β) ^ 2) (tensorSatake (ad b) (two α β)))) :
    ∃ E ∈ M.B.Pos, M.g (sym α β 5) = M.g (two α β) * E := by
  have hr : Rank b 2 := Eventually.of_forall hcard
  have hT : IsTemperedFamily₂ b := (hk.tena F tr).2.2.2.2.1 b 2 hb hr (by norm_num)
  have hA := (D.adj b hb hT).1
  have hc2 : IsUnitaryHeckeCharacter₂ ((α * β) ^ 2) := ((hk.dec F).chr _ hc).2.2.2 2
  have hten : IsTemperedAutomorphic (tensorSatake (ad b) (two α β)) := ((hk.tena F tr).2.1 _ _ hA ht).1
  have t1 := (D.chrT _ hc2).2 _ hA
  have t2 := (D.chrT _ hc2).2 _ hten
  refine ⟨M.g (tw ((α * β) ^ 2) (ad b)), D.pos _ t1.1, ?_⟩
  rw [(M.inj _ _ h5 t2.1).2 hi, t2.2, t1.2, M.mul _ _ hA ht]
  ring

theorem exists_sym_five_iso_twist_tensor (hk : CuspidalityInputs) (tr : TransfersOverField F) (D : BasedRingDictionary M) {α β : Pl F → ℂ} (hc : IsUnitaryHeckeCharacter₂ (α * β)) (ht : IsTemperedAutomorphic (two α β))
    (h5 : IsTemperedAutomorphic (sym α β 5)) {p A : R} (hp : p ∈ M.B.C) (hrk : M.B.rk p = 2) (hpA : p * M.B.θ p = 1 + A)
    (hS : M.g (sym α β 5) = M.g (sing (α * β)) ^ 2 * (A * M.g (two α β))) :
    ∃ b, IsCuspidalFamily b ∧ (∀ v, (b v).card = 2) ∧ Iso (sym α β 5) (tw ((α * β) ^ 2) (tensorSatake (ad b) (two α β))) := by
  obtain ⟨a, ha, hT, rfl⟩ := (M.memC p).1 hp
  have hta : IsTemperedAutomorphic a := ⟨(hk.dec F).ofCusp _ ha, hT⟩
  have hr : Rank a 2 := (D.rank a 2 hta).1 (by exact_mod_cast hrk)
  let b : Fam F := fun v => if (a v).card = 2 then a v else {1, 1}
  have hab : Iso a b := by
    filter_upwards [hr] with v hv
    simp [b, hv]
  have hb : IsCuspidalFamily b := (hk.dec F).isoC _ _ hab ha
  have hTb : IsTemperedFamily₂ b := (hk.l0 F).tempered_of_iso₃ _ _ hab hT
  have htb : IsTemperedAutomorphic b := ⟨(hk.dec F).ofCusp _ hb, hTb⟩
  have hg : M.g a = M.g b := (M.inj _ _ hta htb).2 hab
  obtain ⟨hA, hadj⟩ := D.adj b hb hTb
  have hAe : A = M.g (ad b) := by
    rw [hg] at hpA
    exact add_left_cancel (hpA.symm.trans hadj)
  have hc2 : IsUnitaryHeckeCharacter₂ ((α * β) ^ 2) := ((hk.dec F).chr _ hc).2.2.2 2
  have hten : IsTemperedAutomorphic (tensorSatake (ad b) (two α β)) := ((hk.tena F tr).2.1 _ _ hA ht).1
  have t2 := (D.chrT _ hc2).2 _ hten
  refine ⟨b, hb, fun v => ?_, (M.inj _ _ h5 t2.1).1 ?_⟩
  · by_cases h : (a v).card = 2 <;> simp [b, h]
  · rw [t2.2, M.mul _ _ hA ht, D.chrP _ 2 hc, hS, hAe]

end TransferCuspidality.FirstNonCuspidalPower
namespace TransferCuspidality
open FirstNonCuspidalPower

theorem symM : CuspidalityInputs → AdmissibleTransfers → MOD → BasedRingDictionaryHolds → Core → SymM := by
  intro hk htr hm hd hcore F _ _ adm f α β hf
  have tr : TransfersOverField F := htr.1 F adm
  obtain ⟨R, _, ⟨M⟩⟩ := hm F tr
  have D : BasedRingDictionary M := hd F tr R M
  have hcu : IsCuspidalFamily (two α β) := ⟨f, hf⟩
  obtain ⟨hchr, hta, tow⟩ := D.tow α β hcu
  have hts : ∀ k, IsTemperedAutomorphic (sym α β k) := fun k => (hk.tena F tr).2.2.2.2.2 α β k hcu
  have core := hcore R M.B _ _ _ tow
  beta_reduce at core
  obtain ⟨m, h1, h2, h3, h4, h5, h6, h7, -, -, h10, l2, l3, l4, l6, lT⟩ := core
  have hset : ∀ j, M.B.ContainsCharacter (M.g (sym α β j)) ↔ HasChr α β j := fun j => D.hasC _ (hts j)
  have hsets : {j | 0 < j ∧ M.B.ContainsCharacter (M.g (sym α β j))} = {j | 0 < j ∧ HasChr α β j} := by
    ext j; exact and_congr_right fun _ => hset j
  rw [hsets] at l2 l3 l4 l6
  have hDih : IsDihedral₂ α β ↔ m = 2 := (D.stw _ hta).symm.trans h4
  have g2 : m ≠ 2 → 2 < m := by
    rcases h3 with rfl | rfl | rfl | rfl | rfl <;> intro h <;> first | exact absurd rfl h | exact_mod_cast ENat.natCast_lt_top 2 | norm_num
  have g3 : m ≠ 2 → m ≠ 3 → 3 < m := by
    rcases h3 with rfl | rfl | rfl | rfl | rfl <;> intro h h' <;>
      first | exact absurd rfl h | exact absurd rfl h' | exact_mod_cast ENat.natCast_lt_top 3 | norm_num
  have g4 : m ≠ 2 → m ≠ 3 → m ≠ 4 → 4 < m := by
    rcases h3 with rfl | rfl | rfl | rfl | rfl <;> intro h h' h'' <;>
      first | exact absurd rfl h | exact absurd rfl h' | exact absurd rfl h'' | exact_mod_cast ENat.natCast_lt_top 4 | norm_num
  have hSad := selfTwist_ad_iff_selfTwist_sym_two hk D hcu hta.2 hchr (hts 2)
  have hTet : IsTetrahedral α β ↔ m = 3 := by
    constructor
    · rintro ⟨a, b⟩
      have n2 : m ≠ 2 := fun h => a (hDih.2 h)
      exact (h5 (g2 n2)).1 (hSad.1 b)
    · intro h
      have n2 : m ≠ 2 := by rw [h]; norm_num
      exact ⟨fun a => n2 (hDih.1 a), hSad.2 ((h5 (g2 n2)).2 h)⟩
  have hOct : IsOctahedral α β ↔ m = 4 := by
    constructor
    · rintro ⟨a, b, c⟩
      have n2 : m ≠ 2 := fun h => a (hDih.2 h)
      have n3 : m ≠ 3 := fun h => b (hTet.2 h)
      exact (h6 (g3 n2 n3)).1 ((D.stw _ (hts 3)).2 c)
    · intro h
      have n2 : m ≠ 2 := by rw [h]; norm_num
      have n3 : m ≠ 3 := by rw [h]; norm_num
      exact ⟨fun a => n2 (hDih.1 a), fun a => n3 (hTet.1 a), (D.stw _ (hts 3)).1 ((h6 (g3 n2 n3)).2 h)⟩
  have hIco : IsQuasiIcosahedral α β ↔ m = 6 := by
    constructor
    · rintro ⟨a, b, c, d, hd1, hd2, hd3⟩
      have n2 : m ≠ 2 := fun h => a (hDih.2 h)
      have n3 : m ≠ 3 := fun h => b (hTet.2 h)
      have n4 : m ≠ 4 := fun h => c (hOct.2 h)
      exact (h7 (g4 n2 n3 n4)).1 (ico_fwd hk tr D hchr hta (hts 5) hd1 hd2 hd3)
    · intro h
      have n2 : m ≠ 2 := by rw [h]; norm_num
      have n3 : m ≠ 3 := by rw [h]; norm_num
      have n4 : m ≠ 4 := by rw [h]; norm_num
      obtain ⟨p, hp, A, -, hrk, hpA, -, -, hS, -⟩ := h10 h
      exact ⟨fun a => n2 (hDih.1 a), fun a => n3 (hTet.1 a), fun a => n4 (hOct.1 a),
        exists_sym_five_iso_twist_tensor hk tr D hchr hta (hts 5) hp hrk hpA hS⟩
  refine ⟨m, fun k => ?_, fun k => ?_, h3, hDih, hTet, hOct, hIco, l2, l3, l4, l6, ?_⟩
  · exact (D.cusp _ (hts k)).symm.trans (h1 k)
  · rw [← D.cusp _ (hts k), h2 k]
    refine forall_congr' fun j => forall_congr' fun _ => forall_congr' fun _ => ?_
    have := ip_pow_eq_zero_iff_pole_tw_zero hk D hchr (hts (2 * j)) j
    exact this
  · intro h j hj hch
    exact lT h j hj ((hset j).2 hch)

end TransferCuspidality
