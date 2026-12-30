import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Inflation.CocycleRelation
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Tower
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.ConditionAtP.FixedVectors
namespace ArtinSoluble.R.Bounds
open DiscreteCohomology Setting
variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {A V : Type} [CommRing A] [AddCommGroup V] [Module A V]
  {T : D.Tower} {ρ : Representation A D.GK V} {B B' L : D.Layer} {h h' : D.GK → V}

theorem exists_field (S : Subgroup D.GK) (U : LimitField p) (hU : ∀ g : D.GK, (g : 𝔾 p) ∈ U → g ∈ S) :
    ∃ Z : LimitField p, Z ≤ D.K ∧ ∀ g : D.GK, (g : 𝔾 p) ∈ Z ↔ g ∈ S :=
  ⟨⟨S.map (Subgroup.subtype _), Subgroup.isOpen_mono (H₁ := (U ⊓ D.K).toSubgroup)
    (fun g hg => ⟨⟨g, hg.2⟩, hU _ hg.1, rfl⟩) (U ⊓ D.K).isOpen⟩, fun _ ⟨g, _, e⟩ => e ▸ g.2,
    fun _ => Subgroup.mem_map_iff_mem (Subgroup.subtype_injective _)⟩

theorem exists_zeros (H : LimitField p) (hh : h ∈ Z1 ρ H.toSubgroup) :
    ∃ Z : LimitField p, Z ≤ D.K ∧ ∀ g : D.GK, (g : 𝔾 p) ∈ Z ↔ (g : 𝔾 p) ∈ H ∧ h g = 0 := by
  obtain ⟨U, hU⟩ := hh.1
  refine exists_field ⟨⟨⟨{g | (g : 𝔾 p) ∈ H ∧ h g = 0}, fun {a b} ha hb => ⟨H.mul_mem ha.1 hb.1, ?_⟩⟩,
    ⟨H.one_mem, Z1.map_one hh⟩⟩, fun {a} ha => ⟨H.inv_mem ha.1, ?_⟩⟩ (U.toOpenSubgroup ⊓ H) fun g hg => ⟨hg.2, ?_⟩
  · simp [hh.2 a b ha.1 hb.1, ha.2, hb.2]
  · simpa [Z1.map_one hh, ha.2] using (hh.2 a⁻¹ a (H.inv_mem ha.1) ha.1).symm
  · simpa [Z1.map_one hh] using hU 1 g H.one_mem hg.2 hg.1

theorem exists_fixer {W : Submodule A V} (hW : W ≤ Z0 ρ L.U) :
    ∃ Z : LimitField p, Z ≤ D.K ∧ ∀ g : D.GK, (g : 𝔾 p) ∈ Z ↔ ∀ v ∈ W, ρ g v = v :=
  exists_field ⟨⟨⟨{g | ∀ v ∈ W, ρ g v = v}, fun {a b} ha hb v hv => by simp [ha v hv, hb v hv]⟩, fun v _ => by simp⟩,
    fun {a} ha v hv => by simpa using (congrArg (ρ a⁻¹) (ha v hv)).symm⟩ L.U fun g hg _ hv => hW hv g hg

theorem pow_mem (L : D.Layer) : ∃ n : ℕ, ∀ g ∈ D.Kω, g ^ p ^ n ∈ L.U := (Layer.isGalPExt (le_top : L ≤ ⊤)).pow_mem

theorem exists_fixed (hV : ∀ v : V, p • v = 0) (B : D.Layer) (S : Submodule A V)
    (hS : ∀ g : D.GK, (g : 𝔾 p) ∈ B.U → ∀ v ∈ S, ρ g v ∈ S) {w : V} (hw : w ∈ S) (h0 : w ≠ 0) (hL : w ∈ Z0 ρ L.U) :
    ∃ a ∈ S, a ≠ 0 ∧ a ∈ Z0 ρ B.U := by
  have := AddCommGroup.zmodModule hV
  obtain ⟨n, hn⟩ := pow_mem L
  obtain ⟨a, h1, h2, h3⟩ := Local.exists_fixed (Local.toZModRepresentation p (ρ.comp B.sub.subtype)) (L.sub.subgroupOf B.sub)
    (fun g => ⟨n, hn _ (B.le_Kω g.2)⟩) (AddSubgroup.toZModSubmodule p S.toAddSubgroup) (fun g => hS g g.2) hw h0
    fun g hg => hL g hg
  exact ⟨a, h1, h2, fun g hg => h3 ⟨g, hg⟩⟩

theorem exists_new (T : D.Tower) (B : D.Layer) {x : 𝔾 p} (hx : x ∈ D.K) (U : LimitField p) :
    ∃ w φ, T.New B w ∧ w.IsFrob D.K φ ∧ x⁻¹ * φ ∈ U ∧ ∀ g : 𝔾 p, (g • w).I ≤ U := by
  obtain ⟨u, hu, -, -, hg⟩ := D.exists_goodElt hx U
  obtain ⟨U', hU'⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (D.isOpen_goodElt.preimage (continuous_const_mul (x * u))) (by simpa using hg)
  obtain ⟨q, hq, -, -, hΦ, -, -, -, hM⟩ := chebotarev T.primeSet hg.1 (Set.countable_singleton (U ⊓ U'.toOpenSubgroup ⊓ B.U))
  obtain ⟨hI, hφ⟩ := hM _ rfl
  refine ⟨q.w, q.φ, ⟨(D.good_iff hq.moving.not_mem_pPlaces hq.isFrob).2 ?_, hq.moving, by simpa using hΦ 1,
    fun g hg => (hI 1 (by simpa using hg)).2⟩, hq.isFrob, ?_, fun g y hy => (hI g hy).1.1⟩
  · simpa [mul_assoc] using hU' hφ.1.2
  · simpa [mul_assoc] using U.mul_mem hu hφ.1.1

theorem exists_layer_Γ (O : Subgroup D.Γ) (hO : IsOpen {g | D.toΓ g ∈ O}) :
    ∃ L : D.Layer, L.IsAnticyclotomic₂ ∧ (∀ w ∉ pPlaces p, w.Unram D.K L.U) ∧
      ∀ g : D.GK, (g : 𝔾 p) ∈ L.U ↔ (g : 𝔾 p) ∈ D.Kω ∧ D.toΓ g ∈ O := by
  obtain ⟨Z, hZ⟩ : ∃ Z : LimitField p, ∀ g : D.GK, (g : 𝔾 p) ∈ Z ↔ D.toΓ g ∈ O :=
    ⟨⟨(O.comap D.toΓ.toMonoidHom).map (Subgroup.subtype _), D.K.isOpen.isOpenMap_subtype_val _ hO⟩,
      fun _ => Subgroup.mem_map_iff_mem (Subgroup.subtype_injective _)⟩
  have h1 (g : D.GK) (hg : D.toΓ g = 1) : (g : 𝔾 p) ∈ Z := (hZ g).2 (hg ▸ O.one_mem)
  have hu : ∀ w ∉ pPlaces p, w.Unram D.K (D.Kω ⊓ Z).toSubgroup := fun w hw g hg =>
    ⟨D.K1_le_Kω (D.K1_unram w ⟨hg.1, D.K_le_F hg.2⟩), h1 ⟨g, hg.2⟩ (toTor_inertia hw hg.1)⟩
  have hK (g x : D.GK) : D.toΓ (g * x * g⁻¹) = D.toΓ x := by simp
  refine ⟨⟨D.Kω ⊓ Z, inf_le_left, fun g hg => ⟨D.N_le_Kω hg, h1 ⟨g, D.N_le_K hg⟩ (D.map_N _ hg)⟩,
    fun g hg x hx => ⟨D.conj_mem_Kω (D.basicData_Kc_le_F hg) hx.1, ?_⟩, fun w hw _ => hu w hw⟩,
    ⟨fun g hg x hx => ⟨(Layer.isAnticyclotomic_top (D := D)).abelian g hg x hx, ?_⟩,
      fun g hg => ⟨(Layer.isAnticyclotomic_top (D := D)).inverts g hg, ?_⟩⟩, hu, fun g => and_congr_right' (hZ g)⟩
  · have hxO := (hZ ⟨x, D.Kω_le_K hx.1⟩).1 hx.2
    rcases D.mem_Kc.1 hg with hg | hg
    · exact (hZ (⟨g, hg⟩ * ⟨x, D.Kω_le_K hx.1⟩ * ⟨g, hg⟩⁻¹)).2 (by rwa [hK])
    · simpa [mul_assoc] using (hZ (D.cK (⟨_, hg⟩ * ⟨x, D.Kω_le_K hx.1⟩ * ⟨_, hg⟩⁻¹))).2
        (by rw [D.toT_cK_eq_inv, hK]; exact O.inv_mem hxO)
  · exact h1 (⟨g, hg⟩ * ⟨x, hx⟩ * ⟨g, hg⟩⁻¹ * ⟨x, hx⟩⁻¹) (by rw [map_mul, hK, map_inv, mul_inv_cancel])
  · exact h1 (D.cK ⟨g, D.Kω_le_K hg⟩ * ⟨g, D.Kω_le_K hg⟩) (by rw [map_mul, D.toT_cK_eq_inv, inv_mul_cancel])

theorem exists_nu {B₀ : D.Layer} (hB₀ : T.Bot B₀) (U : LimitField p) :
    ∃ (B B' : D.Layer) (ν : D.GK → ZMod p) (y : D.GK), B ≤ B₀ ∧ T.Over B B' ∧ T.Bot B' ∧
      (y : 𝔾 p) ∈ U ∧ (y : 𝔾 p) ∈ B.U ∧ ν y = 1 ∧
      (∀ a b : D.GK, (a : 𝔾 p) ∈ B.U → (b : 𝔾 p) ∈ B.U → ν (a * b) = ν a + ν b) ∧
      ∀ a : D.GK, (a : 𝔾 p) ∈ B.U → (ν a = 0 ↔ (a : 𝔾 p) ∈ B'.U) := by
  obtain ⟨y, hy, -, -, hg⟩ := D.exists_goodElt D.K.one_mem (U ⊓ B₀.U)
  rw [one_mul] at hg
  obtain ⟨hyK, hg⟩ := hg
  obtain ⟨a, ha, hay⟩ : ∃ a : D.GK → ℤ_[p], IsAnticyclotomicChar _ D.c (pPlaces p) a ∧ a ⟨y, hyK⟩ ≠ 0 := by
    by_contra! h; exact hg (toTor_eq_one.2 h)
  have lay (t : ℤ_[p]) (ht : t ≠ 0) : ∃ B, T.Bot B ∧ T.Over B₀ B ∧ ∀ g : D.GK, (g : 𝔾 p) ∈ B.U ↔ (g : 𝔾 p) ∈ B₀.U ∧ t ∣ a g := by
    let f : D.Γ →* Multiplicative ℤ_[p] := QuotientGroup.lift _
      (MonoidHom.mk' (fun g => Multiplicative.ofAdd (a g)) ha.map_mul) fun g hg => mem_torKer.1 hg a ha
    obtain ⟨L, h1, h2, h3⟩ := exists_layer_Γ ((Ideal.span {t}).toAddSubgroup.toSubgroup.comap f)
      ((IsDedekindDomain.isOpen_of_ne_bot (I := Ideal.span {t}) (by simpa using ht)).preimage ha.continuous)
    exact ⟨B₀ ⊓ L, hB₀.inf_isAnticyclotomic h1 fun w hw => h2 w (T.tame w hw),
      ⟨hB₀, inf_le_left, fun w hw g hg => ⟨hg.2, h2 w hw ⟨hg.1, B₀.le_K hg.2⟩⟩⟩,
      fun g => and_congr_right fun hg => (h3 g).trans ((and_iff_right (B₀.le_Kω hg)).trans Ideal.mem_span_singleton)⟩
  obtain ⟨B, b1, b2, b3⟩ := lay _ hay
  obtain ⟨B', c1, c2, c3⟩ := lay _ (mul_ne_zero hay (Nat.cast_ne_zero.2 hp.out.ne_zero))
  choose! q hq using fun g hg => ((b3 g).1 hg).2
  have hyB := (b3 ⟨y, hyK⟩).2 ⟨hy.2, dvd_rfl⟩
  refine ⟨B, B', fun g => PadicInt.toZMod (q g), ⟨y, hyK⟩, b2.le, ⟨b1, fun g hg => ?_,
    fun w hw g hg => c2.unram w hw ⟨hg.1, b2.le hg.2⟩⟩, c1, hy.1, hyB, ?_, fun g g' hg hg' => ?_, fun g hg => ?_⟩
  · exact (b3 ⟨g, B'.le_K hg⟩).2 (((c3 ⟨g, B'.le_K hg⟩).1 hg).imp_right dvd_of_mul_right_dvd)
  · simp only [(left_eq_mul₀ hay).1 (hq _ hyB), map_one]
  · rw [← map_add]; refine congrArg _ (mul_left_cancel₀ hay ?_)
    rw [mul_add, ← hq g hg, ← hq g' hg', ← hq (g * g') (B.U.mul_mem hg hg'), ha.map_mul]
  · rw [c3, hq g hg, mul_dvd_mul_iff_left hay, and_iff_right (b2.le hg), ← Ideal.mem_span_singleton,
      ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]; rfl

end ArtinSoluble.R.Bounds
