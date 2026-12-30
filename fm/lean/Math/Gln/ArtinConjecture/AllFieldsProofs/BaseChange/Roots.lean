import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.Compatibility
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.ZetaChangeOfLevel
import Gln.ArtinConjecture.AllFields.BaseChange.VanishingOrder.Main
noncomputable section
namespace ArtinAllFields.BaseChange₃.JBaseChange
open ArtinSoluble Iwasawa Fld IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T : F.Lev} {n N : ℕ} {O R : Type} [CommRing O] [IsCoef p O]
  [CommRing R] [IsLocalRing R]

theorem collides_smul {𝔭 : Ideal S.Λ} {w : Place p} {a : 𝔾 p} (ha : a ∈ F.G) (h : S.Collides 𝔭 (a • w)) : S.Collides 𝔭 w := by
  intro g hg
  have e := h (⟨a, ha⟩ * g * ⟨a, ha⟩⁻¹) (Place.conj_mem_D_smul.2 hg)
  rwa [show S.toCl (⟨a, ha⟩ * g * ⟨a, ha⟩⁻¹) = S.toCl g by rw [map_mul, map_mul, map_inv, mul_comm, inv_mul_cancel_left]] at e

theorem van_smul {ψ : F.G → ZMod p} (hψ : ψ ∈ S.homs (ZMod p)) {w : Place p} {a : 𝔾 p} (ha : a ∈ F.G) (h : Van ψ w) :
    Van ψ (a • w) := by
  intro g hg
  have e := h (⟨a, ha⟩⁻¹ * g * ⟨a, ha⟩) (Place.mem_D_smul.1 hg)
  obtain ⟨f, hf⟩ := S.mem_homs_iff.1 hψ
  rw [hf, show S.toCl (⟨a, ha⟩⁻¹ * g * ⟨a, ha⟩) = S.toCl g by rw [map_mul, map_mul, map_inv, mul_comm, mul_inv_cancel_left], ← hf] at e
  exact e

theorem isFrob_step {ψ : F.G → ZMod p} (h : F.IsStep F' ψ) (hψ : ψ ∈ S.homs (ZMod p)) {w : Place p} (hw : w ∉ S) {φ : F.G}
    (hφ : w.IsFrob F.G φ) : w.IsFrob F'.G ((φ : 𝔾 p) ^ if ψ φ = 0 then 1 else p) := by
  obtain ⟨m, -, u⟩ := S.mem_homs_zmod.1 hψ
  have pw : ∀ k : ℕ, ψ (φ ^ k) = k • ψ φ := fun k => by
    induction k with
    | zero => rw [pow_zero, zero_smul]; simpa using m 1 1
    | succ k ih => rw [pow_succ, m, ih, succ_nsmul]
  have hu : w.Unram F.K F'.K := fun g hg => (h.ker ⟨g, hg.2⟩).2 (u w hw _ hg.1)
  have hf : ∀ k : ℕ, (φ : 𝔾 p) ^ k ∈ F'.K.toSubgroup ↔ (if ψ φ = 0 then 1 else p) ∣ k := fun k => by
    rw [show (φ : 𝔾 p) ^ k = ((φ ^ k : F.G) : 𝔾 p) by simp]
    refine (h.ker _).trans ?_
    rw [pw, nsmul_eq_mul, mul_eq_zero]
    split_ifs with e <;> simp [e, ZMod.natCast_eq_zero_iff]
  exact Place.Aux.isFrob_pow hφ (Place.Aux.resDeg_eq (K := F.K) (L := F'.K) hφ h.le hu hf) ((hf _).2 dvd_rfl)

theorem loc_pow {w : Place p} {a : 𝔾 p} (ha : a ∈ w.D ⊓ F.G) (k : ℕ) : S.loc w (a ^ k) = S.loc w a ^ k := by
  have := map_pow (S.locHom w) ⟨a, ha⟩ k
  simpa using this

theorem mem_add {w v : Place p} : v ∈ S.add w ↔ v ∈ S ∨ ∃ a ∈ F.G, a • w = v := Iff.rfl

theorem hecke_baseChange_eq_prod_roots {Th : Theory E O} {ψ : F.G → ZMod p} {x : Pt O (S.Tor (n + 1)) R}
    (P : Th.ComplexesTheorems) (C : Th.Congruence) (h : F.IsStep F' ψ) (hψ : ψ ∈ S.homs (ZMod p)) (hS : S.Large) (hS' : (S.above h.le).Large)
    (hsh : ∀ w ∈ S, Van ψ w ∨ w ∈ pPlaces p ∨ w.IsDeep F.G) (hx : Th.IsPointOfSheet x) (ht : S.IsTransverse (S.ratios x.centre) ψ)
    (hs : (S.above h.le).IsSeedPt (bc x h.le).centre) {w : Place p}
    (hw : w ∉ S) (hd : w.IsDeep F.G ∨ Van ψ w) (hc : ∀ i j, i < j → ¬ S.Collides (S.ratios x.centre i j) w)
    {φ : F.G} (hφ : w.IsFrob F.G φ) : ∃ α : Fin (n + 1) → R, (∀ i, α i - x.chr (S.glob i (S.toCl φ)) ∈ maximalIdeal R) ∧
      Th.hecke x (F.prime w) = ∏ i, (1 - Polynomial.C (α i) * Polynomial.X) ∧
      Th.hecke (bc x h.le) (F'.prime w) = ∏ i, (1 - Polynomial.C (α i ^ if ψ φ = 0 then 1 else p) * Polynomial.X) := by
  have h𝔰 := hx.near.seed
  have hU := P.hypU hS
  have hpl : ∀ i j, i < j → IsPlain S (S.ratios x.centre i j) := fun i j lt => (ratios_free hS.toFull h𝔰 lt.ne).1
  let 𝒬 : Set (Place p) := {v | v.IsDeep F.G ∧ ∀ i j, i < j → ¬ S.Collides (S.ratios x.centre i j) v}
  have h𝒬 : 𝒬 ∈ fresh F := (fresh_deep.mono fun _ a => a.1).and
    (Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => Filter.eventually_imp_distrib_left.2 fun lt => (hpl i j lt).fresh)
  have : ∀ i j, (S.ratios x.centre i j).IsPrime := fun i j => by
    have := h𝔰.prime
    exact inferInstance
  have hp : ∀ i j, (p : S.Λ) ∈ S.ratios x.centre i j := fun i j => by
    rw [Ideal.mem_comap, map_natCast]
    exact h𝔰.eis_le (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  obtain ⟨T₀, h0, new0, -, -, -, -, seed0⟩ := exists_level_isSeed_above hS.toFull h hψ hp h𝔰.seed ht 𝒬 h𝒬
  obtain ⟨T, h2, new2, hTL, hTL'⟩ := exists_level_large_and_above_large (S := T₀.add w) h (S.homs_mono (h0.trans (T₀.le_add w)) hψ) 𝒬 h𝒬
  have h1 : T₀ ≤ T := (T₀.le_add w).trans h2
  have le : S ≤ T := h0.trans h1
  have hwT : w ∈ T := h2 (T₀.mem_add_self w)
  have key : ∀ v ∈ T, v ∉ S → (v.IsDeep F.G ∨ Van ψ v) ∧ ∀ i j, i < j → ¬ S.Collides (S.ratios x.centre i j) v := fun v hv hvS => by
    by_cases a : v ∈ T₀.add w
    · rcases mem_add.1 a with a | ⟨g, hg, rfl⟩
      · exact (new0 v a hvS).imp_left Or.inl
      · exact ⟨hd.imp (fun d => d.conj (Place.Aux.conj_iff hg)) (van_smul hψ hg),
          fun i j lt c => hc i j lt (collides_smul hg c)⟩
    · exact (new2 v hv a).imp_left Or.inl
  obtain ⟨hseed, htr⟩ := isSeedPt_up hU (P.hypU hTL) le h𝔰 fun i j lt v hv hvS => (key v hv hvS).2 i j lt
  obtain ⟨x', hx', hu, hpull, hcentre, hlow⟩ := exists_raise P hS hTL le hx hseed
  have seedT : (T.above h.le).IsSeed fun i j => (((S.ratios x.centre i j).comap (down h0)).comap (down h1)).comap (norm T h.le) := by
    have e := isSeed_up seed0 (T := T.above h.le) h1 fun i j lt v hv hv0 c => by
      have c' := (collides_norm (S := T₀) (by rw [Ideal.mem_comap, map_natCast]; exact hp i j) h.le).1 c
      exact (key v hv fun m => hv0 (h0 m)).2 i j lt ((collides_down h0).1 c')
    convert e using 1
    funext i j
    exact (Ideal.comap_comap (norm T h.le) (down h1)).trans ((congrArg (Ideal.comap · _) (norm_down h1 h.le).symm).trans (Ideal.comap_comap (down (S := T₀.above h.le) (T := T.above h.le) h1) (norm T₀ h.le)).symm)
  have hsT : (T.above h.le).IsSeedPt (bc x' h.le).centre := by
    rw [Pt.centre_pull, hcentre]
    obtain ⟨he, hr, -⟩ := ratios_baseChangeSeed h.le (P.hypU hTL) (P.hypU hTL') hseed.eis_le
    refine ⟨have := hseed.prime; inferInstance, he, ?_⟩
    change (T.above h.le).IsSeed ((T.above h.le).ratios (baseChangeSeed h.le (upSeed le x.centre)))
    rw [hr, (ratios_upSeed hU (P.hypU hTL) le).1]
    convert seedT using 1
    funext i j
    refine congrArg (Ideal.comap (norm T h.le)) ?_
    exact ((Ideal.comap_comap (down h1) (down h0)).trans (congrArg (Ideal.comap · _) (down_down h0 h1))).symm
  have hb : Th.IsPointOfSheet (bc x' h.le) := on_baseChange P C h (S.homs_mono le hψ) hTL hTL' (fun v hv => by
      by_cases a : v ∈ S
      · exact hsh v a
      · exact (key v hv a).1.elim (fun d => .inr (.inr d)) Or.inl)
    hx' (hcentre ▸ htr ψ hψ ht) hsT
  have e : (bc x' h.le).pull ((S.above h.le).toTor (T.above h.le) _ le_rfl) = bc x h.le := by rw [pull_baseChange h.le le, hpull]
  have low := levels P (S := S.above h.le) (T := T.above h.le) hS' hTL' le (bc x' h.le) hb.near (unramified_baseChange h.le hu)
    (bc x h.le) e.symm (near_baseChange h.le hx.near hs)
  refine ⟨fun i => x'.chr (T.emb i (T.loc w φ)), fun i => ?_, (hlow.on_iff.1 hx').2 w hwT hw φ hφ, ?_⟩
  · have a : of O (T.emb i (T.loc w φ)) - of O (T.emb i (S.mapH T le_rfl (S.sec (S.toCl φ)))) ∈ x'.centre := by
      rw [hcentre, Ideal.mem_comap, map_sub, push_of, push_of, torMap_emb, torMap_emb]
      convert x.centre.zero_mem using 1
      rw [sub_eq_zero]
      refine congrArg (fun c => of O (S.emb i (S.sec c))) ?_
      change Cl.map le_rfl le (T.art _) = Cl.map le_rfl le (T.art _)
      rw [Lev.map_art_mapH_eq_art S le, hU.artin_section, T.artin_loc hwT φ hφ.mem_D, ← cl_coe]
      exact (Cl.map_cl _ _ φ.2).trans (cl_coe _)
    rw [Ideal.mem_comap, map_sub, ← Pt.coe_chr, ← Pt.coe_chr] at a
    have b : x.chr (S.glob i (S.toCl φ)) = x'.chr (T.emb i (S.mapH T le_rfl (S.sec (S.toCl φ)))) := by
      rw [← hpull, Pt.chr_pull, ← torMap_emb]; rfl
    rw [b]
    exact a
  · have hφ' := isFrob_step h hψ hw hφ
    refine ((low.on_iff.1 hb).2 w hwT hw _ hφ').trans ?_
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Pt.chr_pull, torMap_emb, (T.above h.le).levelNormHom_loc T h.le hwT hφ'.mem, loc_pow ⟨hφ.mem_D, φ.2⟩, map_pow, map_pow,
      Units.val_pow_eq_pow_val]

end ArtinAllFields.BaseChange₃.JBaseChange
