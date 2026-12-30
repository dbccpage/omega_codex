import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.AuxiliaryFields.Defs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Levels
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.AuxiliaryFields.CharacterLifting
open ArtinSoluble Gal PadicInt
variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {F : LimitField p} (h : D.IsExt F)

theorem K_le : (D.extend h).K.K ≤ D.k := fun _ m => D.K_le_k m.1

theorem not_dvd_two (D : Setting p) : ¬ p ∣ 2 * D.L₀.toSubgroup.relIndex D.F :=
  hp.out.not_dvd_mul (Nat.not_dvd_of_pos_of_lt two_pos (by have := D.B.seven_le; omega)) D.coprime

theorem stable_all (gal : IsGaloisExt D.F.toSubgroup F) : IsStable D.F (D.extend h).all.set := fun g m w k => ⟨Place.isMoving_smul.2 k.1, fun x i => by
  have j := k.2 (Place.mem_D_smul.1 i)
  have a : x ∈ D.Γ := by simpa [mul_assoc] using D.galois_Γ.conj_mem g m _ ⟨j.1.1, j.2⟩
  exact ⟨⟨a.1, by simpa [mul_assoc] using gal.conj_mem g m _ j.1.2⟩, a.2⟩⟩

theorem exists_class {γ} (hγ : Anti (D.extend h) D.F ∅ γ) (ne : ∃ g ∈ (D.extend h).Γ, γ g ≠ 0) :
    ∃ c : (D.extend h).K.G → ZMod p, ((∀ S : (D.extend h).K.Lev, c ∈ S.homs (ZMod p)) ∧ ∃ g, (D.extend h).K.ε g = 1 ∧ c g ≠ 0) ∧
      ∀ g, γ g.1 = 0 → c g = 0 := by
  have le (g : (D.extend h).K.G) : g.1 ∈ D.F.toSubgroup ⊓ (D.extend h).E.E := K_le h g.2
  generalize D.extend h = D' at *
  have m (S : D'.K.Lev) : (fun g : D'.K.G => γ g) ∈ S.homs ℤ_[p] := S.mem_homs_padic.2 ⟨fun g x => hγ.add _ (le g) _ (le x),
    hγ.cont.comp_continuous continuous_subtype_val le, fun w n g => hγ.unr w (fun k => n (S.isLevel.2 (Or.resolve_right k id))) _ (le g)⟩
  obtain ⟨u, hu⟩ : ∃ u : D'.K.G, ∀ g : D'.K.G, γ u ∣ γ g :=
    ⟨_, fun g => IsDiscreteValuationRing.addVal_le_iff_dvd.1 (Function.argmin_le (fun g : D'.K.G => IsDiscreteValuationRing.addVal _ (γ g)) g)⟩
  have u0 : γ u ≠ 0 := ne.elim fun g k => ne_zero_of_dvd_ne_zero k.2 (hu ⟨g, D'.Γ_le_K k.1⟩)
  choose δ e using hu
  have z (g : D'.K.G) (k : γ g = 0) : δ g = 0 := mul_left_cancel₀ u0 (by rw [← e, k, mul_zero])
  refine ⟨BaseChange₃.bar δ, ⟨fun S => BaseChange₃.LocalLines.bar_mem ⟨fun g x => mul_left_cancel₀ u0 (by rw [mul_add, ← e, ← e, ← e]; exact (m S).1 g x),
    fun g k => z g ((m S).2 g k)⟩, ?_⟩, fun g k => by rw [BaseChange₃.bar, z g k, map_zero]⟩
  have nd := not_dvd_two D'
  have : (D'.L₀.toSubgroup.subgroupOf D'.F).Normal := ⟨fun x h g => D'.galois.conj_mem g g.2 x h⟩
  have i : (u ^ D'.L₀.toSubgroup.relIndex D'.F).1 ∈ D'.L₀ := (D'.L₀.toSubgroup.subgroupOf D'.F).pow_index_mem ⟨u, D'.K_le_F u.2⟩
  generalize D'.L₀.toSubgroup.relIndex D'.F = n at nd i
  have Γ := D'.central i D'.c_mem
  obtain ⟨g, g1, g2⟩ : ∃ g : D'.K.G, D'.K.ε g = 1 ∧ g.1 * (u ^ n).1 = complexConjugation p * (u ^ n).1 * (complexConjugation p)⁻¹ :=
    ⟨⟨_, D'.Γ_le_K Γ⟩, Γ.2, inv_mul_cancel_right _ _⟩
  have a := hγ.add _ (le g) _ (le (u ^ n))
  rw [g2, hγ.anti _ (le _)] at a
  have b : γ (u ^ n).1 = n * γ u := BaseChange₃.LocalLines.hom_pow (m ⟨_, isLevel_pPlaces _⟩) u n
  refine ⟨g, g1, ?_⟩
  rwa [BaseChange₃.bar, show δ g = -(2 * n : ℕ) from mul_left_cancel₀ u0 (by rw [← e]; push_cast; linear_combination -a - 2 * b), map_neg, neg_ne_zero, map_natCast,
    Ne, ZMod.natCast_eq_zero_iff]

theorem van_of_frob {A : Type} [AddCommGroup A] [TopologicalSpace A] [T1Space A] {v : (D.extend h).K.Prime} (sp : v.place.D ≤ (D.extend h).K.G)
    {x : 𝔾 p} (m : x ∈ D.F) {w : Place p} (e : x • w = v.place) (f : 𝔾 p → A)
    (add : ∀ g ∈ D.k, ∀ h ∈ D.k, f (g * h) = f g + f h) (cont : Continuous fun g : D.k.toSubgroup => f g)
    (anti : ∀ g ∈ D.k, f (complexConjugation p * g * (complexConjugation p)⁻¹) = -f g) (unr : ∀ g ∈ D.k, g ∈ v.place.I → f g = 0) (z : f (frob v) = 0)
    (g : (D.extend h).K.G) (i : g.1 ∈ w.D) : f g = 0 := by
  let φ : D.k.toSubgroup →* Multiplicative A := .mk' (fun g => .ofAdd (f g)) fun g h => add _ g.2 _ h.2
  have cj {x g} (a : x ∈ D.k) (b : g ∈ D.k) : f (x * g * x⁻¹) = f g :=
    show φ (⟨x, a⟩ * ⟨g, b⟩ * ⟨x, a⟩⁻¹) = φ ⟨g, b⟩ by rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  have j : x * g * x⁻¹ ∈ v.place.D := e ▸ Place.conj_mem_D_smul.2 i
  obtain ⟨y, a : f y = 0, b : y.1 = _⟩ := (isFrob_frob v).D_le (K := (D.extend h).K.K) (H := φ.ker.map (Subgroup.subtype _))
    (D.k.isClosed.isClosedMap_subtype_val _ ((isClosed_singleton (x := (0 : A))).preimage cont))
    (fun g k => ⟨⟨g, K_le h k.2⟩, unr g (K_le h k.2) k.1, rfl⟩) ⟨⟨_, K_le h (frob v).2⟩, z, rfl⟩ ⟨j, sp j⟩
  have k := K_le h g.2
  by_cases n : x ∈ D.E.E
  · rwa [b, cj ⟨m, n⟩ k] at a
  have := cj (x := x * (complexConjugation p)⁻¹) ⟨D.F.mul_mem m (D.F.inv_mem D.c_mem), (Subgroup.mul_mem_iff_of_index_two D.E.index_eq).2
    (iff_of_false n fun c => D.c_notMem ⟨D.c_mem, (Subgroup.inv_mem_iff _).1 c⟩)⟩ (D.galois_k.conj_mem _ D.c_mem _ k)
  rw [← neg_eq_zero, ← anti _ k, ← this, ← a, b]
  congr 1; group

theorem exists_anti {Q} (st : IsStable D.F Q) {τ : D.k.toSubgroup → ℤ_[p]} (add : ∀ g h, τ (g * h) = τ g + τ h) (cont : Continuous τ)
    (unr : ∀ w ∉ Q, ∀ g, g.1 ∈ w.I → τ g = 0) (triv : ∀ w ∈ pPlaces p, ∀ g, g.1 ∈ w.D → τ g = 0) {M n : ℕ} {χ} (hχ : Unr D D.F M χ)
    (eq : ∀ g, toZModPow M (τ g) = n * χ g) :
    ∃ γ, Anti (D.extend h) D.F Q γ ∧ (∀ w ∈ pPlaces p, ∀ g ∈ w.D ⊓ D.F, γ g = 0) ∧ ∀ g ∈ D.k, toZModPow M (γ g) = (2 * n : ℕ) * χ g := by
  let c (g : D.k.toSubgroup) : D.k.toSubgroup := ⟨_, D.galois_k.conj_mem _ D.c_mem _ g.2⟩
  have cm (g h) : c (g * h) = c g * c h := Subtype.ext conj_mul.symm
  have cc (g) : c (c g) = g := Subtype.ext <| calc complexConjugation p * (complexConjugation p * g * (complexConjugation p)⁻¹) * (complexConjugation p)⁻¹
    _ = (complexConjugation p * complexConjugation p) * g * (complexConjugation p * complexConjugation p)⁻¹ := by simp only [mul_inv_rev, mul_assoc]
    _ = g := by rw [complexConjugation_sq₂]; simp
  obtain ⟨γ, e⟩ : ∃ γ : 𝔾 p → ℤ_[p], ∀ g : D.k.toSubgroup, γ g = τ g - τ (c g) := 
    ⟨Function.extend Subtype.val (fun g => τ g - τ (c g)) fun _ => 0, fun g => Subtype.val_injective.extend_apply _ _ g⟩
  have a (g h : D.k.toSubgroup) : γ (g * h).1 = γ g + γ h := by rw [e, e, e, cm, add, add]; ring
  have b (g) : γ (c g) = -γ g := by rw [e, e, cc, neg_sub]
  refine ⟨γ, ⟨fun g m h n => a ⟨g, m⟩ ⟨h, n⟩, continuousOn_iff_continuous_restrict.2 ((cont.sub (cont.comp (f := c) (by fun_prop))).congr fun g => (e g).symm),
    fun g m => b ⟨g, m⟩, fun w n g m i => ?_⟩, fun w m g i => ?_, fun g m => ?_⟩
  · rw [e ⟨g, m⟩, unr w (n ∘ .inr) ⟨g, m⟩ i, unr (complexConjugation p • w) (fun k => n (.inr (inv_smul_smul (complexConjugation p) w ▸ st _ (D.F.inv_mem D.c_mem) _ k)))
      (c ⟨g, m⟩) (Place.conj_mem_I_smul.2 i), sub_self]
  · have k := D.L_le_k (D.split m i)
    rw [e ⟨g, k⟩, triv w m ⟨g, k⟩ i.1, triv (complexConjugation p • w) (by simpa) (c ⟨g, k⟩) (Place.conj_mem_D_smul.2 i.1), sub_self]
  · rw [e ⟨g, m⟩, map_sub, eq, eq, show χ (c ⟨g, m⟩) = _ from hχ.anti g m]; push_cast; ring

theorem index_pos (A B : LimitField p) : 0 < A.toSubgroup.relIndex B.toSubgroup :=
  Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := A.toSubgroup.subgroupOf B.toSubgroup))

theorem index_le {G : Type*} [Group G] (ε : G →* ℤ_[p]ˣ) (H : Subgroup G) (a : ℕ) (h : ∀ g, g ∈ H ↔ (p : ℤ_[p]) ^ a ∣ ε g - 1) : H.index ≤ p ^ a := by
  obtain ⟨f, e⟩ : ∃ f : G →* (ZMod (p ^ a))ˣ, ∀ g, (f g).1 = toZModPow a (ε g).1 := by
    generalize toZModPow (p := p) a = r
    exact ⟨(Units.map r.toMonoidHom).comp ε, fun _ => rfl⟩
  have : H = f.ker := Subgroup.ext fun g => by
    rw [h, ← Ideal.mem_span_singleton, ← ker_toZModPow, RingHom.sub_mem_ker_iff, map_one, MonoidHom.mem_ker, Units.ext_iff, e, Units.val_one]
  rw [this, Subgroup.index_ker]
  exact (Nat.card_le_card_of_injective (fun x : f.range => x.1.1) fun _ _ e => Subtype.ext (Units.ext e)).trans (Nat.card_zmod _).le

theorem not_dvd_nat {a x y z m n : ℕ} (x0 : 0 < x) (z0 : 0 < z) (hx : x ≤ p) (hz : z ≤ p ^ a) (hy : y ∣ z * m) (hm : ¬ p ∣ 2 * m) (e : x * y = n) :
    ¬ p ^ (a + 2) ∣ 2 * n := fun d => by
  obtain ⟨r, k⟩ := hy
  have : p ^ (a + 2) ∣ z * x := (hp.out.coprime_pow_of_not_dvd hm).symm.dvd_of_dvd_mul_left (d.trans ⟨r, by rw [← e]; linear_combination 2 * x * k⟩)
  exact (Nat.pow_lt_pow_right hp.out.one_lt (show a + 1 < a + 2 by omega)).not_ge ((Nat.le_of_dvd (Nat.mul_pos z0 x0) this).trans (Nat.mul_le_mul hz hx))

theorem index_dvd (D : Setting p) : D.K.G.relIndex D.k.toSubgroup ∣ D.L.toSubgroup.relIndex D.L₀.toSubgroup * D.L₀.toSubgroup.relIndex D.F.toSubgroup := by
  have a := Subgroup.relIndex_mul_relIndex D.L.toSubgroup D.L₀.toSubgroup D.F.toSubgroup (fun _ m => m.1) D.galois.le
  have b := Subgroup.relIndex_mul_relIndex D.K.G D.k.toSubgroup D.F.toSubgroup D.K_le_k D.k_le_F
  have c := Subgroup.relIndex_dvd_of_le_left (H := D.L.toSubgroup) (K := D.K.G) D.F.toSubgroup D.L_le_K
  have := dvd_trans (dvd_trans (Dvd.intro _ b) c) (dvd_of_eq a.symm)
  exact this

theorem not_dvd_index (idx : F.toSubgroup.relIndex D.F = p) : ¬ p ^ (D.a + 2) ∣ 2 * (D.extend h).K.G.relIndex D.k := by
  have a := (Subgroup.relIndex_le_of_le_right (H := F.toSubgroup) (K := D.K.G) (L := D.F.toSubgroup) D.K_le_F (index_pos F D.F).ne').trans idx.le
  have b : D.L.toSubgroup.relIndex D.L₀.toSubgroup ≤ p ^ D.a :=
    index_le ((eps p).toMonoidHom.comp D.L₀.toSubgroup.subtype) (D.L.toSubgroup.subgroupOf D.L₀.toSubgroup) D.a fun g => D.mem_L.trans (and_iff_right g.2)
  have e := Subgroup.relIndex_mul_relIndex (D.K.G ⊓ F.toSubgroup) D.K.G D.k.toSubgroup inf_le_left D.K_le_k
  rw [Subgroup.inf_relIndex_left] at e
  have := not_dvd_nat (index_pos F D.K.K) (index_pos D.L D.L₀) a b (index_dvd D) (not_dvd_two D) e
  rw [show (D.extend h).K.G = D.K.G ⊓ F.toSubgroup from rfl]
  exact this

end ArtinAllFields.EF.LocalAtP.AuxiliaryFields.CharacterLifting
