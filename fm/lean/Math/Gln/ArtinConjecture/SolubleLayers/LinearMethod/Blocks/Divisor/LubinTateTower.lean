import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.LubinTateFrobenius
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ClassFieldTheory.ArtinMapComparison
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilReciprocity
noncomputable section
section
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain PowerSeries WithZero ClassFieldsTheory ClassFieldsTheory.LT ClassFieldsTheory.LA Filter Topology
attribute [local irreducible] PadicHodge.res
namespace LocalCoefficients.Gal
variable {l : ℕ} [Fact l.Prime] {x : Pt} {j : Qb →+* Ql l} {e : x.K →+* Ql l}

theorem blk_deg (h : T.Emb x j e) : ∃ f : ℕ, 0 < f ∧ x.q = l ^ f ∧
    ∀ (w : x.W) γ (n : ℕ), w.1 = PadicHodge.res j γ → (ArtinSoluble.L.HasDeg γ n ↔ f * deg x.k x.P w = -n) := by
  let y := WeilDeligneTheory.ptP ⊥ inferInstance x.P x.max
  obtain ⟨e, he⟩ := ClassFieldsTheory.LT.exists_emb (y := y) h.1
  obtain ⟨hq, -⟩ := ArtinSoluble.L.ClassFieldTheory₃.base he rfl
  obtain ⟨hW, f, f0, q, hf, -⟩ := weil.sub y x ⟨bot_le, rfl⟩
  refine ⟨f, f0, by rw [q, hq], fun w γ n hw => ?_⟩
  rw [ArtinSoluble.L.HasDeg, ArtinSoluble.L.ClassFieldTheory₃.deg_iff he.1 rfl hq, ← hw, ← hf _ w.2]
  exact ⟨fun h => h.deg_eq, fun h => h ▸ WeilDeligneTheory.isDeg_deg (hW.le w.2).1⟩

theorem blk_lift {M : PadicHodge.PadicCoeffField l} [FiniteDimensional ℚ_[l] M] {ϖ : PadicHodge.OE M} {f : ℕ} (u : PadicHodge.IsUnif M ϖ)
    (c : Nat.card (PadicHodge.OE M ⧸ Ideal.span {ϖ}) = l ^ f) (f0 : 0 < f) {t : ℕ → ℂ_[l]} (T : Tow ((PadicHodge.O.thS M.val).comp al ϖ) (l ^ f) t) (ht : ∀ n, ‖t n‖ < 1) :
    ∃ Z : PadicHodge.IntegersTensorAinf M, Fr f Z = (al ϖ + Z ^ (l ^ f - 1)) * Z ∧ PadicHodge.O.thS M.val (al ϖ + Z ^ (l ^ f - 1)) = 0 ∧
      ∀ (g : PadicHodge.Γ l) (a : PadicHodge.OE M) c, (∀ b : PadicHodge.OE M, g b = b) → Br ϖ (l ^ f) a c →
      (∀ n, PadicHodge.σC g (t n) = E (ι := (PadicHodge.O.thS M.val).comp al) (fun a => PadicHodge.O.norm_thetaEmbedding_le_one M.val (al a)) (ht n) c) →
      ∃ r, sT g (Fr f Z) = al a * Fr f Z + Fr f Z ^ 2 * r := by
  have S := lubinTateFrobeniusData_of_isUnif u f0
  obtain ⟨Z, h1, h2⟩ := S.lift T.2.2 ht
  have e0 := h1 0
  rw [lubinTatePoly_eq_mul S.h2] at e0
  have z := (h2 0).2.trans T.1
  rw [← e0, map_mul] at z
  refine ⟨Z (0 + 1), ?_⟩
  rw [Fr_Z u c f0 h1]
  exact ⟨e0.symm, (mul_eq_zero.1 z).resolve_right ((h2 (0 + 1)).2.trans_ne T.2.1), fun g a c e br k =>
    S.gal ht T.1 h1 h2 (sT g) (PadicHodge.σC g) (PadicHodge.O.cmap_algebraMap_TO _) (sT_e0 e) (th_sT e) br k⟩

set_option maxHeartbeats 400000 in
theorem blk_point (h : T.Emb x j e) (M : PadicHodge.PadicCoeffField l) [FiniteDimensional ℚ_[l] M] (F : x.K ≃+* M) (hF : ∀ a, (F a : Ql l) = e a) :
    ∃ (ϖ : PadicHodge.OE M) (f : ℕ) (Z : PadicHodge.IntegersTensorAinf M), PadicHodge.IsUnif M ϖ ∧ 0 < f ∧ Fr f Z = (al ϖ + Z ^ (l ^ f - 1)) * Z ∧
      PadicHodge.O.thS M.val (al ϖ + Z ^ (l ^ f - 1)) = 0 ∧ ∀ (w : x.W) γ, w.1 = PadicHodge.res j γ → ∃ a r, sT γ (Fr f Z) = al a * Fr f Z + Fr f Z ^ 2 * r ∧
        (ArtinSoluble.L.HasDeg γ 0 → a.1 = e (weilReciprocityMap x w)) ∧ (e (weilReciprocityMap x w) = ϖ → a = 1 ∧ ArtinSoluble.L.HasDeg γ f) := by
  obtain ⟨f, f0, hf, hd⟩ := blk_deg h
  obtain ⟨p, hp⟩ := ex_unif x
  obtain ⟨t, ht⟩ := ex_tow (e := e) hp
  have L := lr hp
  have T := tow ht
  have hz := T.lt (norm_io_lt_one_of_unif h.2.1 hp) (two_le x)
  let s : O x →+* PadicHodge.OE M := (e.comp (inO x)).codRestrict (PadicHodge.OE M) fun r => ⟨hF _ ▸ (F _).2, (norm_integerEmbedding_eq r).symm.trans_le (norm_integerEmbedding_le_one h.2.1 r)⟩
  have sv : ∀ r, (s r : Ql l) = e (inO x r) := fun _ => rfl
  have ex : ∀ b ∈ M, ‖b‖ ≤ 1 → ∃ r, e (inO x r) = b := fun b hb h1 => by
    have e1 : e (F.symm ⟨b, hb⟩) = b := by rw [← hF, F.apply_symm_apply]
    obtain ⟨r, hr⟩ := exO (le_of h.2.1 (e1.symm ▸ h1))
    exact ⟨r, hr ▸ e1⟩
  have u : PadicHodge.IsUnif M (s p) := ⟨(s p).2.1, (map_ne_zero e).2 (p_ne hp), (norm_integerEmbedding_eq p).symm.trans_lt (norm_io_lt_one_of_unif h.2.1 hp), fun b hb h1 => by
    obtain ⟨r, rfl⟩ := ex b hb h1.le
    rw [sv, ← norm_integerEmbedding_eq, ← norm_integerEmbedding_eq]
    exact (dvd_le h.2.1 (n := 1) ((pow_one p).symm ▸
      (dvd_iff_nu hp).2 fun a => h1.ne ((norm_integerEmbedding_eq r).symm.trans ((unit_of h.2.1).1 a)))).trans_eq (pow_one _)⟩
  let S : O x ≃+* PadicHodge.OE M := .ofBijective s ⟨fun a b H => integerInclusion_injective (e.injective (congrArg Subtype.val H)), fun b => (ex b b.2.1 b.2.2).imp fun _ => Subtype.ext⟩
  have c := ((card_quot S _ IsLocalRing.residue_surjective (a := p) fun _ => dvd_iff_res hp).trans (card_q x)).trans hf
  rw [show S p = s p from rfl] at c
  have i : ∀ r, (PadicHodge.O.thS M.val).comp al (s r) = io e r := fun r => thS_al _
  clear S; clear_value s
  obtain ⟨Z, h1, h2, h3⟩ := blk_lift u c f0 (by rw [i, ← hf]; exact T) hz
  refine ⟨s p, f, Z, u, f0, h1, h2, fun w γ hw => ?_⟩
  have m : γ ∈ PadicHodge.localGaloisComap j x.k x.P := show PadicHodge.res j γ ∈ x.D from hw ▸ (weil.le x).2 w.2
  have fx (b : PadicHodge.OE M) : γ b = b := (ex b b.2.1 b.2.2).elim fun r e => e ▸ (mem_decompositionSubgroup_iff_fixes h).1 m _
  obtain ⟨a, c', hb, act⟩ := exists_lubinTateEndomorphism_tower_eq h.2.1 hp T hz (s := fun n => PadicHodge.σC γ (cC l (t n))) ⟨by simp [ht.1], by simpa using T.2.1, fun n => by
    have := congrArg (PadicHodge.σC γ) (T.2.2 n)
    rwa [map_add, map_mul, map_pow, galois_fixes_integerEmbedding h m] at this⟩
  obtain ⟨r, hr⟩ := h3 γ (s a) (c'.map s) fx
    (hf ▸ hb.map s (two_le x)) fun n => (act n).trans (LocalFieldAnalysis.E_comp _ s _ i _ _).symm
  refine ⟨s a, r, hr, fun d => (sv a).trans <| congrArg e (lubinTateAction_eq_reciprocity ClassFieldsTheory.classFieldTheory_of_reciprocity h hp ht hz hw
    ((weil.ker x _ w.2).1.1 (by simpa [f0.ne'] using (hd w γ 0 hw).1 d)) hb act), fun k => ?_⟩
  have k : weilReciprocityMap x w = Units.mk0 _ (p_ne hp) := Units.ext (e.injective (k.trans (sv p)))
  have k0 : ∀ n, γ⁻¹ (t n) = t n := LocalFieldAnalysis.fixes ClassFieldsTheory.classFieldTheory_of_reciprocity h (π := Units.mk0 _ (p_ne hp)) hp ht (g := (weilGroupInclusion x w)⁻¹)
    (by rw [map_inv, ← hw]; rfl) (k ▸ localArtinMap_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity x w)
  obtain rfl : a = 1 := eq_of_dvd h.2.1 hp fun n => (T.inj (norm_integerEmbedding_le_one h.2.1) L hz n hb (isLubinTateEndomorphism_one_X L.two)).1 (by
    rw [← act, E_X]; exact (PadicHodge.σC_coe _ _).trans (congrArg (cC l) (γ.symm_apply_eq.1 (k0 n)).symm))
  have d : deg x.k x.P w = -1 := exp_injective (by rw [← rec_val ClassFieldsTheory.classFieldTheory_of_reciprocity, k]; exact hp)
  exact ⟨map_one s, (hd w γ f hw).2 (by simp [d])⟩
end LocalCoefficients.Gal
end

namespace ArtinSoluble.L.Blk.Div
open PadicHodge
open LocalCoefficients.Gal (al Fr sT)
variable {p : ℕ} [hp : Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K]

theorem norm_recip_le {v w : weil K} : ‖(recip v : K)‖ ≤ ‖(recip w : K)‖ ↔ deg w.1 ≤ deg v.1 := by
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (Module.finrank_pos (R := ℚ_[p]) (M := K)).ne', norm_recip, norm_recip,
    zpow_le_zpow_iff_right₀ (Nat.one_lt_cast.2 hp.1.one_lt), neg_le_neg_iff]

variable (K) in
structure Point where
  ϖ : OE K
  f : ℕ
  Z : IntegersTensorAinf K
  Φ : weil K
  unif : PadicHodge.IsUnif K ϖ
  isFrob : IsFrob Φ
  deg_eq : deg Φ.1 = f
  recip_eq : (recip Φ : K) = ⟨ϖ, ϖ.2.1⟩
  frob : Fr f Z = (al ϖ + Z ^ (p ^ f - 1)) * Z
  theta : O.thS K.val (al ϖ + Z ^ (p ^ f - 1)) = 0
  act : ∀ w : weil K, ∃ a r, sT (gal w.1) (Fr f Z) = al a * Fr f Z + Fr f Z ^ 2 * r ∧ (deg w.1 = 0 → (recip w : K) = ⟨a, a.2.1⟩) ∧ (w = Φ → a = 1)

instance : Nonempty (Point K) := by
  obtain ⟨j, ⟨X⟩⟩ : ∃ j, Nonempty (ClassFieldTheory₃.Model K j) := ⟨_, ⟨ClassFieldTheory₃.model K⟩⟩
  obtain ⟨ϖ, f, Z, u, f0, h1, h2, H⟩ := LocalCoefficients.Gal.blk_point X.emb K X.E fun _ => rfl
  have dg (w : Weil p) (n : ℕ) : HasDeg (gal w) n ↔ deg w = n := by simp [← exists_weil_iff, gal_injective.eq_iff]
  obtain ⟨Φ, hΦ⟩ := recip_surjective (Units.mk0 (⟨ϖ, ϖ.2.1⟩ : K) fun h => u.2.1 (congrArg Subtype.val h))
  choose v v1 v2 using fun w : weil K => X.artin_eq_iff.1 ((recip_eq_iff w _).1 rfl)
  choose a r a1 a2 a3 using fun w => H _ _ (v1 w)
  obtain ⟨a3, d⟩ := a3 Φ (by rw [v2, hΦ]; rfl)
  replace d := (dg Φ f).1 d
  refine ⟨ϖ, f, Z, Φ, u, ?_, d, congrArg Units.val hΦ, h1, h2, fun w =>
    ⟨a w, r w, a1 w, fun h => Subtype.ext ((a2 w ((dg w 0).2 h)).trans (v2 w)).symm, fun h => h ▸ a3⟩⟩
  obtain ⟨Ψ, h⟩ := exists_isFrob K
  have lt : ‖(recip Ψ : K)‖ < 1 := by simpa using mt (norm_recip_le (v := 1) (w := Ψ)).1 h.1.not_ge
  rwa [IsFrob, ← (Int.le_of_dvd (by omega) (h.2 Φ)).antisymm (norm_recip_le.1 (hΦ ▸ u.2.2.2 _ (recip Ψ).1.2 lt))]

end ArtinSoluble.L.Blk.Div
