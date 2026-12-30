import Gln.AnabelianGeometry.Foundations.MagnusExpansion.RankThreeSymbolDigitStatements

namespace PadicSections
namespace MagnusFiltration

open Matrix

theorem s3glue : RankThreeSurfaceImplication := by
  intro hR0 hR1 hR2 hG1 hR3e hR3g hR3a hR3b
  intro p _ hp g hg4 F _ _ x hpres ab hab habm habx e he w r hrw
  have hg3 : 3 ≤ g := by omega
  have hg1 : 1 ≤ g := by omega
  obtain ⟨κ, hκad, hκe⟩ := hR0 p hp g hg4 e he
  obtain ⟨hxinj, hPdeg, hPwt, hPsat, hPT, hPnil, hB1a, hB1, hB3i, hyp96⟩ := hR1 p hp g hg3 w
  obtain ⟨_, _, _, _, _, hmulx, hder1, hderadd, hdersmul, hmulfil, hderfil, hderhom⟩ :=
    hR2 p hp g hg3 r w κ hκad
  obtain ⟨_, _, hstep, hanti, htop, hbot, hcomm, _, _, _⟩ :=
    hG1 p hp g hg1 F x hpres ab hab habm habx w (by omega)
  choose gen hgen hyp415 using hR3g p hp g hg3 F x hpres ab hab habm habx κ hκad w r hrw
  have hgeninj : Function.Injective gen := by
    intro a b hab'
    by_contra hne
    have h1 : κ (ab (gen a)) a = κ (ab (gen b)) a := by rw [hab']
    rw [hgen a, hgen b] at h1
    simp [Pi.single_apply, hne] at h1
  have hsgex : ∃ sg : ℕ → F → IntWordComb (SL g),
      (∀ m, w ≤ m → ∀ f ∈ SurfaceMagnusStep p g w x m, IsSymbolModDigits p g w r hg1 κ x m f (sg m f)) ∧
      ∀ a, sg w (gen a) = Finsupp.single [a] 1 := by
    classical
    refine ⟨fun m f => if h : ∃ a, m = w ∧ f = gen a then Finsupp.single [h.choose] 1
      else symbolModDigits p g w r hg1 κ x m f, ?_, ?_⟩
    · intro m hm f hf
      dsimp only
      by_cases h : ∃ a, m = w ∧ f = gen a
      · obtain ⟨a, rfl, rfl⟩ := id h
        rw [dif_pos h]
        have hc : h.choose = a := hgeninj h.choose_spec.2.symm
        rw [hc]
        exact hyp415 a
      · rw [dif_neg h]
        have hex := hR3e p hp g hg3 F x hpres ab hab habm habx κ hκad w r hrw m hm f hf
        have e1 : symbolModDigits p g w r hg1 κ x m f = hex.choose := dif_pos hex
        rw [e1]
        exact hex.choose_spec
    · intro a
      have h : ∃ a', w = w ∧ gen a = gen a' := ⟨a, rfl, rfl⟩
      dsimp only
      rw [dif_pos h]
      exact congrArg (fun b => Finsupp.single [b] (1 : ℤ)) (hgeninj h.choose_spec.2.symm)
  obtain ⟨sg, hOK, hsgen⟩ := hsgex
  obtain ⟨hmul, hpre, hsucc, hpow, hdeg1⟩ :=
    hR3a p hp g hg3 F x hpres ab hab habm habx κ hκad w r hrw sg hOK
  obtain ⟨hcsym, hraise, hprop, hpower⟩ :=
    hR3b p hp g hg3 F x hpres ab hab habm habx κ hκad w r hrw gen hgen sg hOK
  refine ⟨
    { E := SL g
      fin := inferInstance
      dec := inferInstance
      wt := fun _ => w
      x := rankThreeLetter g hg3
      x_inj := hxinj
      x_wt := fun _ => rfl
      wt_ge := fun _ => le_rfl
      P := rankThreeSymbolSubgroup g hg1
      P_deg := hPdeg
      P_wt := hPwt
      P_sat := hPsat
      P_T := hPT
      P_nil := hPnil
      B1a := hB1a
      B1 := hB1
      B3i := hB3i
      LinearMapCondition := hyp96 },
    { S := SurfaceMagnusStep p g w x
      anti := hanti
      top := htop w le_rfl
      comm := fun m => by
        rw [← htop w le_rfl]
        exact (hcomm w m).trans (hanti (by omega))
      sg := sg
      symbol_mem_P := fun m hm f hf => (hOK m hm f hf).1
      auxElement_mem := fun m hm f hf => (hOK m hm f hf).2.1
      symbolMul₂ := hmul
      auxiliary_compat := hpre
      succ_relation := hsucc
      pow := hpow },
    κ, gen, s3mulN p r g hg1 κ, normalFormDerivation p r g hg1 κ, fun _ => rfl, hstep, hbot,
    fun m m' _ _ => hcomm m m', hκe, hgen, hsgen, hdeg1, hmulfil, hmulx, hcsym, hder1,
    hderfil, hderhom, hderadd, hdersmul, hraise, hprop, hpower⟩

end MagnusFiltration
end PadicSections
