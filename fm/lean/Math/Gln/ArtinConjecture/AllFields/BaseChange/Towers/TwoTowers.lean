import Gln.ArtinConjecture.AllFields.BaseChange.Main.Defs
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TowerExistence.Basic
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TowerExistence.Main
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TowerLayerClasses.ClassesAndUnits
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TowerTransfer.PairLift
noncomputable section
namespace ArtinAllFields.BaseChange₃
open ArtinSoluble Iwasawa Fld
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T : F.Lev} {ψ ξ : F.G → ℤ_[p]} {ψ' : F'.G → ℤ_[p]} {n : ℕ}
  {𝔭 : Ideal S.Λ}

theorem exists_towers (hS : S.Full) {ψ₀ : F.G → ZMod p} (h : F.IsStep F' ψ₀) (hψ : ψ₀ ∈ S.homs (ZMod p))
    (hsh : ∀ w ∈ S, Van ψ₀ w ∨ w ∈ pPlaces p ∨ w.IsDeep F.G) {𝓛 𝓝 : Set (Ideal S.Λ)} (hf : 𝓝.Finite) (h𝓝 : ∀ 𝔭 ∈ 𝓝, IsPlain S 𝔭)
    (sub : 𝓛 ⊆ 𝓝) (h𝓛 : ∀ 𝔭 ∈ 𝓛, S.IsLink 𝔭 ∧ S.zetaDifferential ψ₀ ∉ 𝔭) :
    ∃ (T : F.Lev) (le : S.DeepLE T) (ψ ξ : _), (∀ 𝔭 ∈ 𝓝, Spares S T 𝔭) ∧ bar ψ = ψ₀ ∧ IsTowers T ψ ξ ∧
      ∀ 𝔭 ∈ 𝓛, IsTowerLink T ψ ξ (𝔭.comap (down le.le)) :=
  ArtinAllFieldsProofs.TowerMarkedPrimes.main_towers hS h hψ hsh hf h𝓝 sub h𝓛

theorem IsTwin.van_iff (h : IsTwin S ψ ξ) (l : IsLayer ψ n ψ') {w : Place p} (hw : w ∈ S) : Van ψ' w ↔ Van (bar ψ) w := by
  have hp : (p : ℤ_[p]) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne p))
  constructor
  · intro hv
    by_cases hψ : Van ψ w
    · intro g hg; simp [bar, hψ g hg]
    · obtain ⟨g, hg, hga, -⟩ := h.onto w hw hψ ((p : ℤ_[p]) ^ n) 0
      have hm : ↑g ∈ F'.G := (l.mem_iff g).2 (by rw [hga])
      have e := l.eq ⟨g, hm⟩
      rw [hv ⟨g, hm⟩ hg, mul_zero] at e
      exact absurd (e.trans hga).symm hp
  · intro hb g hg
    by_cases hψ : Van ψ w
    · have e := l.eq g
      rw [hψ (Fld.res l.le g) hg] at e
      exact (mul_eq_zero.1 e).resolve_left hp
    · obtain ⟨g₁, hg₁, hga, -⟩ := h.onto w hw hψ 1 0
      have e := hb g₁ hg₁
      simp [bar, hga] at e
theorem IsTwin.layer (h : IsTwin S ψ ξ) (l : IsLayer ψ n ψ') :
    IsTwin (S.above l.le) ψ' (ξ ∘ Fld.res l.le) ∧ F'.q = F.q ∧ F'.dε = F.dε ∘ Fld.res l.le := by
  have hp : (p : ℤ_[p]) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne p))
  have hq : F'.q = F.q := by
    obtain ⟨g, -, hσ, hg0, -⟩ := h.witness E.v E.v_mem
    exact ArtinAllFieldsProofs.TowerMarkedPrimes.q_eq_of_mem l.le ((l.mem_iff g).2 (by rw [hg0]; exact dvd_zero _)) hσ
  have hd := ArtinAllFieldsProofs.TowerMarkedPrimes.dε_res l.le hq
  have van : ∀ w ∈ S, Van ψ' w ↔ Van ψ w := fun w hw => by
    rw [h.van_iff l hw]
    refine ⟨fun hb => ?_, fun hv g hg => by simp [bar, hv g hg]⟩
    by_contra hψ
    obtain ⟨g₁, hg₁, hga, -⟩ := h.onto w hw hψ 1 0
    have e := hb g₁ hg₁
    simp [bar, hga] at e
  refine ⟨⟨⟨fun a b => ?_, fun k hk => ?_⟩, ArtinAllFieldsProofs.TowerMarkedPrimes.comp_res_mem_homs l.le h.hom', ?_, ?_, ?_, ?_, ?_⟩, hq, hd⟩
  · apply mul_left_cancel₀ hp
    rw [mul_add, l.eq, l.eq, l.eq, map_mul, h.hom.1]
  · have e := l.eq k
    rw [h.hom.2 _ (ArtinAllFieldsProofs.TowerMarkedPrimes.res_mem_clKer l.le hk)] at e
    exact (mul_eq_zero.1 e).resolve_left hp
  · exact fun w hw hv g hg => h.split w hw ((van w hw).1 hv) (Fld.res l.le g) hg
  · exact fun w hw => (h.shallow w hw).imp (van w hw).2 (Or.imp id fun hd => hd.mono l.le)
  · intro w hw hv a b
    obtain ⟨g, hg, ha, hb⟩ := h.onto w hw (mt (van w hw).2 hv) ((p : ℤ_[p]) ^ n * a) b
    have hm : ↑g ∈ F'.G := (l.mem_iff g).2 (by rw [ha]; exact dvd_mul_right _ _)
    exact ⟨⟨g, hm⟩, hg, mul_left_cancel₀ hp ((l.eq ⟨g, hm⟩).trans ha), hb⟩
  · intro w hw
    obtain ⟨g, hg, hσ, ha, hb⟩ := h.witness w hw
    have hm : ↑g ∈ F'.G := (l.mem_iff g).2 (by rw [ha]; exact dvd_zero _)
    refine ⟨⟨g, hm⟩, hg, ?_, (mul_eq_zero.1 ((l.eq ⟨g, hm⟩).trans ha)).resolve_left hp, hb⟩
    rw [Fld.σ, hd]
    exact hσ
  · obtain ⟨w, hw, hdw, hv⟩ := h.v₀
    exact ⟨w, hw, hdw.mono l.le, mt (van w hw).1 hv⟩

theorem IsTowers.shift (h : IsTowers S ψ ξ) : IsTowers S (ψ + (p : ℤ_[p]) • ξ) ξ := by
  obtain ⟨⟨hom, hom', split, shallow, onto, witness, v₀⟩, lines, generate⟩ := h
  have hv : ∀ w ∈ S, Van (ψ + (p : ℤ_[p]) • ξ) w ↔ Van ψ w := fun w hw => by
    refine ⟨fun hv => ?_, fun hv g hg => by simp [hv g hg, split w hw hv g hg]⟩
    by_contra hψ
    obtain ⟨g, hg, ha, hb⟩ := onto w hw hψ 0 1
    have e := hv g hg
    simp [ha, hb, NeZero.ne p] at e
  have hbar : bar (ψ + (p : ℤ_[p]) • ξ) = bar ψ := funext fun g => by simp [bar]
  refine ⟨⟨add_mem hom (Submodule.smul_mem _ _ hom'), hom', fun w hw k => split w hw ((hv w hw).1 k),
    fun w hw => (shallow w hw).imp_left (hv w hw).2, fun w hw k a b => ?_, fun w hw => ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨g, hg, ha, hb⟩ := onto w hw (mt (hv w hw).2 k) (a - (p : ℤ_[p]) * b) b
    exact ⟨g, hg, by simp [ha, hb], hb⟩
  · obtain ⟨g, hg, hσ, ha, hb⟩ := witness w hw
    exact ⟨g, hg, hσ, by simp [ha, hb], hb⟩
  · obtain ⟨w, hw, hd, k⟩ := v₀
    exact ⟨w, hw, hd, mt (hv w hw).1 k⟩
  · obtain ⟨φ₀, L⟩ := lines
    refine ⟨φ₀, add_mem hom (Submodule.smul_mem _ _ hom'), L.hom₀, ?_, ?_, ?_⟩
    · rw [hbar]; exact L.moves
    · rw [hbar]; exact fun w hw k => ⟨(hv w hw).2 (L.split w hw k).1, (L.split w hw k).2⟩
    · rw [hbar]; exact L.line
  · intro P _ f hP hf hi hs g hε hg hg'
    exact generate P f hP hf hi (fun w hw hd k => hs w hw hd ((hv w hw).2 k)) g hε (by simpa [hg'] using hg) hg'
theorem IsTowerLink.shift (h : IsTowers S ψ ξ) (h𝔭 : IsTowerLink S ψ ξ 𝔭) : IsTowerLink S (ψ + (p : ℤ_[p]) • ξ) ξ 𝔭 := by
  have fψ := Lev.isFn_of_mem h.hom
  have fξ := Lev.isFn_of_mem h.hom'
  have fd : S.IsFn F.dε := Lev.isFn_dε
  have hz : padicIntHom p S.Λ (p : ℤ_[p]) = (p : S.Λ) := map_natCast _ p
  have e1 : S.zetaMul (ψ + (p : ℤ_[p]) • ξ) = S.zetaMul ψ + (p : S.Λ) * S.zetaMul ξ := by
    rw [ArtinAllFieldsProofs.TowerMarkedPrimes.zetaMul_add_smul fψ fξ, hz]
  have e2 : S.zetaMul (F.dε * (ψ + (p : ℤ_[p]) • ξ)) = S.zetaMul (F.dε * ψ) + (p : S.Λ) * S.zetaMul (F.dε * ξ) := by
    rw [mul_add, mul_smul_comm, ArtinAllFieldsProofs.TowerMarkedPrimes.zetaMul_add_smul (fd.mul fψ) (fd.mul fξ), hz]
  have hp := h𝔭.p_mem
  refine ⟨h𝔭.toIsLink, ?_, ?_, ArtinAllFieldsProofs.TowerMarkedPrimes.smoothOn_mono ?_ h𝔭.pairs⟩
  · rw [e1]
    exact fun k => h𝔭.transverse ((Ideal.add_mem_iff_left _ (Ideal.mul_mem_right _ _ hp)).1 k)
  · rw [e1, e2]
    refine fun k => h𝔭.det ?_
    convert k using 1
    ring
  · rintro η ⟨S₀, g, q, q', le, hT, hvan, hq, hq', hpair⟩
    exact ⟨S₀, g, q, q', le, hT.shift,
      fun w hw k a ha => by simp [hvan w hw k a ha, h.split w hw (hvan w hw k) a ha], hq, hq', hpair⟩

theorem IsTowers.isTowerLayer_above (h : IsTowers S ψ ξ) (l : IsLayer ψ n ψ') : IsTowerLayer (S.above l.le) ψ' (ξ ∘ Fld.res l.le) :=
  have t := (h.toIsTwin.layer l).1
  { t with
    large := { ArtinAllFieldsProofs.TowerLayerClassesUnits.full h l t with l2 := h.lines.elim fun _ hφ => hφ.l2_layer l }
    span := ArtinAllFieldsProofs.TowerLayerClassesUnits.span h l t
    indep := ArtinAllFieldsProofs.TowerLayerClassesUnits.indep h l t }

theorem IsTowerLink.isTowerLayerLink_above (h : IsTowers S ψ ξ) (h𝔭 : IsTowerLink S ψ ξ 𝔭) (l : IsLayer ψ n ψ') :
    IsTowerLayerLink (S.above l.le) ψ' (𝔭.comap (norm S l.le)) := by
  obtain ⟨-, hq, hd⟩ := h.toIsTwin.layer l
  obtain ⟨hs', ht', hz'⟩ := l.isSimple h.hom h𝔭.toIsZero h𝔭.transverse
  have hS : S.HasSplitArtinAndInjectiveUnits := hypU_of_full (h.isTowerLayer_above (isLayer_zero ψ)).large.toFull
  have hS' : (S.above l.le).HasSplitArtinAndInjectiveUnits := hypU_of_full (h.isTowerLayer_above l).large.toFull
  have rank : SmoothOn (S.above l.le) (𝔭.comap (norm S l.le))
      {η ∈ (S.above l.le).homs ℤ_[p] | ∀ w ∈ S.above l.le, Van ψ' w ∨ Van η w} := by
    refine ArtinAllFieldsProofs.KummerDualityUnramified.smooth_transfer l.le hd hS hS' h𝔭.toIsZero h𝔭.zeta'_mem (isSimple_of_isLink h𝔭.toIsLink) hs' h𝔭.pairs ?_
    rintro η ⟨S₀, g, q, q', h0, h₀, hvan, hqS, hqS', hP⟩
    exact ArtinAllFieldsProofs.KummerDualityUnramified.pair_lift l.le h0 hS hS' (hypU_of_full (h₀.isTowerLayer_above (isLayer_zero ψ)).large.toFull) l.mem_iff l.eq h₀.hom hd hq hvan hP hqS hqS'
  refine ⟨isLink_iff.2 ⟨hs'.toIsZero, ?_, fun a b c k => rank a b c fun η hη => k η hη.1⟩, ht', rank⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : F' = F := Fld.ext (SetLike.ext fun g =>
      ⟨fun hg => l.le hg, fun hg => (l.mem_iff ⟨g, hg⟩).2 (by rw [pow_zero]; exact one_dvd _)⟩)
    have e : norm S l.le = RingHom.id S.Λ := RingHom.ext fun x => by
      show push ℤ_[p] (Cl.map (K := F'.G) (L := F'.G) _ le_rfl) x = x
      refine (congrArg (fun f => push ℤ_[p] f x) (?_ : _ = ContinuousMonoidHom.id _)).trans (push_id x)
      refine ContinuousMonoidHom.ext fun y => ?_
      obtain ⟨z, rfl⟩ := toCl_surjective _ _ y
      rw [← cl_coe z]
      exact Cl.map_cl (le_refl F'.G) le_rfl z.2
    rw [Ideal.mem_comap, e]
    exact h𝔭.zeta'_mem
  · have k := hz' hn F.σ S.σ_mem
    rw [show F.σ ∘ Fld.res l.le = F'.σ from funext fun g => congrArg PadicInt.toZMod (congrFun hd g).symm] at k
    exact (dzeta_σ_mem hs'.toIsZero.p_mem).1 k

end ArtinAllFields.BaseChange₃
