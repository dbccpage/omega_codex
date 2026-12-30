import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.ApproximantHypotheses
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicBaseChange.ChainBaseChange
set_option autoImplicit false
set_option linter.style.haveILetI false
open Filter NumberField

theorem ArtinGalois.ApproximantBaseChange.baseChangeFormAll_holds : ArtinGalois.ApproximantBaseChange.BaseChangeFormAll := by
  unfold ArtinGalois.ApproximantBaseChange.BaseChangeFormAll ArtinGalois.ZV.CuspidalBaseChangeIsForm ArtinGalois.ZV.AllSl
  intro _ J D c A 𝔊 φ0 𝓕 a b Sl Bz _ hcyc _ _ _ χ x Fs _ R
  filter_upwards [R.chain] with n ⟨h0, hsteps, _⟩
  intro φ' hbc π hπ
  letI := R.inst n
  haveI : IsTotallyComplex D.K := ArtinGaloisProofs.CyclicTowerBaseChangeForm.totCx (p := J.p) (by have := J.h7; omega) hcyc
  have hle : D.K ≤ R.F R.m n := h0 ▸ ArtinGaloisProofs.CyclicTowerBaseChangeForm.chain_le (F := fun i => R.F i n) hsteps
  exact ArtinGaloisProofs.CyclicTowerBaseChangeForm.exists_form_baseChange_tower hle (ArtinGaloisProofs.CyclicTowerBaseChangeForm.tower_chain (F := fun i => R.F i n) hle h0 rfl hsteps) hbc π hπ
