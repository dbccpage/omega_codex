import Gln.ArtinConjecture.AllFields.BaseChange.Main.InitialPointDefs
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.FibreTangentSpace.Derivatives
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.FibreTangentSpace.Components
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.FibreTangentSpace.Determinant
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.NormFibre.Main
noncomputable section
namespace ArtinAllFields.BaseChange₃
open ArtinSoluble Iwasawa Fld
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T : F.Lev} {ψ ξ : F.G → ℤ_[p]} {ψ' : F'.G → ℤ_[p]} {n : ℕ}
  {w₀ : Place p} {𝔭 : Ideal S.Λ}

theorem IsTowerLayerLink.exists_unit (h : IsTowerLayer S ψ ξ) (h𝔭 : IsTowerLayerLink S ψ 𝔭) :
    ∃ a ∈ S.U, a ∈ nrm S (bar ψ) ∩ nrm S (bar ξ) ∧ S.zetaDifferential (S.kummerClass a) ∉ 𝔭 := by
  obtain ⟨η, ⟨hη, hvan⟩, hne⟩ : ∃ η, (η ∈ S.homs ℤ_[p] ∧ ∀ w ∈ S, Van ψ w ∨ Van η w) ∧ S.zetaMul η ∉ 𝔭 := by
    by_contra! H
    have := h𝔭.rank 1 0 0 fun η hη => ⟨0, by simpa using H η hη⟩
    exact h𝔭.prime.ne_top ((Ideal.eq_top_iff_one _).2 this.1)
  have hS := hypU_of_full h.large.toFull
  obtain ⟨a, ha, e⟩ := kummerClass_surjective_of_hypU hS (ArtinAllFieldsProofs.TowerLinkDeterminant.bar_mem hη)
  refine ⟨a, ha, ?_, fun k => hne ((dzeta_bar_mem h𝔭.p_mem hη).1 (e ▸ k))⟩
  have key : ∀ v : S.primes, comp S (bar ψ) v a = 0 ∧ comp S (bar ξ) v a = 0 := fun v => by
    rcases hvan _ (S.mem_primes.1 v.2) with hv | hv
    · obtain ⟨g, hg, eg⟩ := ArtinAllFieldsProofs.TowerLinkDeterminant.comp_eq (A := ZMod p) v a
      rw [eg (ArtinAllFieldsProofs.TowerLinkDeterminant.bar_mem h.hom), eg (ArtinAllFieldsProofs.TowerLinkDeterminant.bar_mem h.hom')]
      exact ⟨by rw [bar, hv g hg, map_zero], by rw [bar, h.split _ (S.mem_primes.1 v.2) hv g hg, map_zero]⟩
    · obtain ⟨x, hx⟩ := (van_kummerClass_iff_of_hypU hS ha v).1 (fun g hg => by rw [e, bar, hv g hg, map_zero])
      have part_eq : S.part {v} a = S.part {v} (S.incl v x ^ p) := S.ext_proj fun u => by
        rw [S.proj_part, S.proj_part]
        split_ifs with hu
        · rw [Set.mem_singleton_iff] at hu
          subst hu
          rw [map_pow, S.proj_incl, hx]
        · rfl
      simp only [comp, part_eq]
      exact ⟨ArtinAllFieldsProofs.TowerLinkDeterminant.comp_pow (ArtinAllFieldsProofs.TowerLinkDeterminant.bar_mem h.hom) v _, ArtinAllFieldsProofs.TowerLinkDeterminant.comp_pow (ArtinAllFieldsProofs.TowerLinkDeterminant.bar_mem h.hom') v _⟩
  exact ⟨fun v => (key v).1, fun v => (key v).2⟩

theorem IsTowerLayer.cutsCl_embed (h : IsTowerLayer S ψ ξ) (hw : w₀ ∈ S) (hv : ¬ Van ψ w₀) :
    CutsCl S (nrm S (bar ψ) ∩ nrm S (bar ξ) ∪ Set.range (S.loc w₀)) 0 1 := by
  intro Ω _ _ _
  rw [cuts_zero_one]
  refine ArtinAllFieldsProofs.TowerLinkDeterminant.maximal_le₀ (p := p) le_sup_right fun φ hφ c => ?_
  obtain ⟨a, b, e⟩ := ArtinAllFieldsProofs.TowerLinkDeterminant.span_class h φ fun x hx => hφ _ ⟨x, Or.inl hx, rfl⟩
  have k : ∀ g : F.G, ↑g ∈ w₀.D → a * bar ψ g + b * bar ξ g = 0 := fun g hg => by
    rw [← e, ← S.artin_loc hw g hg, hφ _ ⟨_, Or.inr ⟨_, rfl⟩, rfl⟩, toAdd_one]
  obtain ⟨g1, d1, e1, e1'⟩ := h.onto w₀ hw hv 1 0
  obtain ⟨g2, d2, e2, e2'⟩ := h.onto w₀ hw hv 0 1
  have ha : a = 0 := by simpa [bar, e1, e1'] using k g1 d1
  have hb : b = 0 := by simpa [bar, e2, e2'] using k g2 d2
  refine Multiplicative.toAdd.injective ?_
  rw [← S.toCl_out c, e, ha, hb]
  simp

theorem IsTowerLayerLink.cuts_embed (h : IsTowerLayer S ψ ξ) (h𝔭 : IsTowerLayerLink S ψ 𝔭) : CutsLink S 𝔭 1 (nrm S (bar ψ)) 0 1 := by
  intro Ω _ _ _ x hx
  rw [cuts_zero_one]
  obtain ⟨v₀, hv₀, -, hv⟩ := h.v₀
  obtain ⟨g1, d1, e1, -⟩ := h.onto v₀ hv₀ hv 1 0
  obtain ⟨g2, d2, e2, e2'⟩ := h.onto v₀ hv₀ hv 0 1
  refine ArtinAllFieldsProofs.TowerLinkDeterminant.maximal_le₁ (p := p) (e := ψ ∘ S.out) (g := S.toCl g1) (f := x.taylor S.zeta)
    (le_sup_right.trans le_sup_left) (ArtinAllFieldsProofs.TowerLinkDeterminant.isAdd_out h.hom) ?_ (fun φ hφ c hc => ?_)
    (Ideal.mem_sup_right (Ideal.subset_span (Or.inl rfl))) ?_
  · rw [Function.comp_apply, ArtinAllFieldsProofs.TowerLinkDeterminant.hom_out h.hom, e1, map_one]
  · obtain ⟨a, b, e⟩ := ArtinAllFieldsProofs.TowerLinkDeterminant.span_class h φ fun y hy => hφ _ ⟨y, hy.1, rfl⟩
    have k := hφ _ ⟨_, ArtinAllFieldsProofs.TowerLinkDeterminant.loc_mem_nrm (ArtinAllFieldsProofs.TowerLinkDeterminant.bar_mem h.hom) hv₀ g2 d2 (by simp [bar, e2]), rfl⟩
    rw [S.artin_loc hv₀ g2 d2] at k
    have hb : b = 0 := by
      have := e g2
      rw [k] at this
      simpa [bar, e2, e2'] using this.symm
    refine Multiplicative.toAdd.injective ?_
    rw [← S.toCl_out c, e, hb, show bar ψ (S.out c) = 0 from hc]
    simp
  · exact fun k => h𝔭.transverse (hx ▸ (RingHom.mem_ker.2 ((Fld.Lev.apply_zetaMul (Fld.Lev.isFn_of_mem h.hom) x).trans k)))

theorem IsTowerLink.cuts_embed (h : IsTowers S ψ ξ) (h𝔭 : IsTowerLink S ψ ξ 𝔭) (l : IsLayer ψ 1 ψ') :
    ∃ a ∈ (S.above l.le).U, IsOfFinOrder ((S.above l.le).mapH S l.le a) ∧ a ∈ nrm _ (bar ψ') ∩ nrm _ (bar (ξ ∘ Fld.res l.le)) ∧
      CutsLink _ (𝔭.comap (norm S l.le)) a (nrm _ (bar ψ') ∩ nrm _ (bar (ξ ∘ Fld.res l.le))) 0 1 := by
  have st := IsTowers.isTowerLayer_above h l
  have hS' : (S.above l.le).HasSplitArtinAndInjectiveUnits := hypU_of_full st.large.toFull
  have hfull : S.Full := (IsTowers.isTowerLayer_above h (isLayer_zero ψ)).large.toFull
  have hS : S.HasSplitArtinAndInjectiveUnits := hypU_of_full hfull
  obtain ⟨s, hsU, hord, -, hks, -, -⟩ := exists_root hfull
  have hsf : IsOfFinOrder s := orderOf_pos_iff.1 (hord ▸ pow_pos (Fact.out : p.Prime).pos _)
  obtain ⟨x₀, hx₀⟩ := IsTwin.nrm_le_range h.toIsTwin l (fun v => ArtinAllFieldsProofs.TowerLinkDeterminant.comp_torsion h.hom v hsf : s ∈ nrm S ψ)
  obtain ⟨a, haU, hma⟩ := exists_unit_norm (S := S) l.le hS' (n := 1) (ψ := fun g => PadicInt.toZModPow 1 (ψ g))
    ⟨fun g g' => by simp [h.hom.1], fun g hg => by simp [h.hom.2 g hg]⟩
    (fun g => by rw [l.mem_iff, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton])
    (x := x₀) (hx₀ ▸ hsU)
  rw [hx₀] at hma
  have haf : IsOfFinOrder ((S.above l.le).mapH S l.le a) := hma ▸ hsf
  refine ⟨a, haU, haf, ArtinAllFieldsProofs.TowerLinkDeterminant.mem_nrm_layer h.toIsTwin l haf, fun Ω _ _ _ x hx => ?_⟩
  rw [cuts_zero_one]
  obtain ⟨hs', htr, hd⟩ := IsLayer.isSimple l h.hom h𝔭.toIsZero h𝔭.transverse
  have := h𝔭.prime
  let κ := 𝔭.ResidueField
  let y : Pt ℤ_[p] S.LevelClassGroup κ := algebraMap S.Λ κ
  have hy : ∀ μ, y μ = 0 ↔ μ ∈ 𝔭 := fun μ => Ideal.algebraMap_residueField_eq_zero
  have : CharP κ p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by rw [← map_natCast y, hy]; exact h𝔭.p_mem)
  have hpsi : ψ ∘ Fld.res l.le = (p : ℤ_[p]) • ψ' := funext fun g => by
    rw [Function.comp_apply, ← l.eq g, pow_one, Pi.smul_apply, smul_eq_mul]
  have hM : measureIntegral (y.taylor (norm S l.le ((S.above l.le).zetaDifferential ((S.above l.le).kummerClass a)))) (ψ ∘ S.out) = 0 := by
    rw [← ArtinAllFieldsProofs.TowerLinkDeterminant.map_norm_int h.hom l.le, hpsi, (Fld.Lev.isFn_of_mem st.hom).int_smul, map_natCast, map_mul, map_mul,
      map_natCast, map_natCast, CharP.cast_eq_zero, zero_mul]
  have hne := ArtinAllFieldsProofs.TowerLinkDeterminant.norm_dzeta_ne l.le hS hS' h.hom h.hom' h𝔭 hs' haU (hma ▸ hks) y hy
  rw [hM, mul_zero] at hne
  obtain ⟨v₀, hv₀, -, hv⟩ := st.v₀
  obtain ⟨g1, d1, e1, e1'⟩ := st.onto v₀ hv₀ hv 1 0
  obtain ⟨g2, d2, e2, e2'⟩ := st.onto v₀ hv₀ hv 0 1
  refine ArtinAllFieldsProofs.TowerLinkDeterminant.maximal_le₂ (p := p) (e := ψ' ∘ (S.above l.le).out) (e' := (ξ ∘ Fld.res l.le) ∘ (S.above l.le).out) (g := (S.above l.le).toCl g1) (g' := (S.above l.le).toCl g2)
    (f := x.taylor (S.above l.le).zeta) (f' := x.taylor ((S.above l.le).zetaDifferential ((S.above l.le).kummerClass a))) (le_sup_right.trans le_sup_left) (ArtinAllFieldsProofs.TowerLinkDeterminant.isAdd_out st.hom)
    (ArtinAllFieldsProofs.TowerLinkDeterminant.isAdd_out st.hom') ?_ ?_ ?_ ?_ (fun φ hφ c hc hc' => ?_)
    (Ideal.mem_sup_right (Ideal.subset_span (Or.inl rfl))) (Ideal.mem_sup_right (Ideal.subset_span (Or.inr rfl))) ?_ ?_ ?_
  · rw [Function.comp_apply, ArtinAllFieldsProofs.TowerLinkDeterminant.hom_out st.hom, e1, map_one]
  · rw [Function.comp_apply, ArtinAllFieldsProofs.TowerLinkDeterminant.hom_out st.hom, e2, map_zero]
  · rw [Function.comp_apply, ArtinAllFieldsProofs.TowerLinkDeterminant.hom_out st.hom', e1', map_zero]
  · rw [Function.comp_apply, ArtinAllFieldsProofs.TowerLinkDeterminant.hom_out st.hom', e2', map_one]
  · obtain ⟨α, β, e⟩ := ArtinAllFieldsProofs.TowerLinkDeterminant.span_class st φ fun z hz => hφ _ ⟨z, hz, rfl⟩
    refine Multiplicative.toAdd.injective ?_
    rw [← (S.above l.le).toCl_out c, e, show bar ψ' ((S.above l.le).out c) = 0 from hc, show bar (ξ ∘ Fld.res l.le) ((S.above l.le).out c) = 0 from hc']
    simp
  · exact fun k => htr (hx ▸ RingHom.mem_ker.2 ((Fld.Lev.apply_zetaMul (Fld.Lev.isFn_of_mem st.hom) x).trans k))
  · refine (Fld.Lev.apply_zetaMul (Fld.Lev.isFn_of_mem st.hom') x).symm.trans ?_
    rw [← RingHom.mem_ker, hx]
    have e0 : bar (ξ ∘ Fld.res l.le) = bar ξ ∘ Fld.res l.le := rfl
    have k0 := hd one_pos (bar ξ) (ArtinAllFieldsProofs.TowerLinkDeterminant.bar_mem h.hom')
    refine (dzeta_bar_mem hs'.p_mem st.hom').1 ?_
    rw [e0]
    exact k0
  · intro k
    refine hne (mul_eq_zero.2 (Or.inr ?_))
    rw [← ArtinAllFieldsProofs.TowerLinkDeterminant.map_norm_int h.hom' l.le, hy, ← Ideal.mem_comap, ← hx, RingHom.mem_ker]
    refine Eq.trans ?_ k
    rw [Fld.Lev.map_int _ (Fld.Lev.isFn_of_mem st.hom'), ← Pt.taylor_apply]
    rfl

theorem IsTowerLayer.cutsCl_fixed (h : IsTowerLayer S ψ ξ) (l : IsLayer ψ n ψ') (hS' : (S.above l.le).HasSplitArtinAndInjectiveUnits) (hw : w₀ ∈ S) (hd : w₀.IsDeep F.G)
    (hv : ¬ Van ψ w₀) :
    ∃ R, CutsCl (S.above l.le) ((S.above l.le).mapH S l.le ⁻¹' torsionUniformiserSubgroup S ψ ∪ Set.range ((S.above l.le).loc w₀)) (splitRank S ψ) R :=
  ArtinAllFieldsProofs.LinearFormCutsDescent.fibre_cutsCl h l hS' hw hv

theorem IsTowerLayerLink.cuts_fixed (h : IsTowerLayer S ψ ξ) (h𝔭 : IsTowerLayerLink S ψ 𝔭) (l : IsLayer ψ n ψ') (hS' : (S.above l.le).HasSplitArtinAndInjectiveUnits) :
    ∃ a ∈ (S.above l.le).U, IsOfFinOrder ((S.above l.le).mapH S l.le a) ∧ ∃ m R, m + 1 = splitRank S ψ ∧
      CutsLink _ (𝔭.comap (norm S l.le)) a ((S.above l.le).mapH S l.le ⁻¹' torsionUniformiserSubgroup S ψ) m R :=
  ArtinAllFieldsProofs.LinearFormCutsDescent.fibre_cutsLink h h𝔭 l hS'

end ArtinAllFields.BaseChange₃
