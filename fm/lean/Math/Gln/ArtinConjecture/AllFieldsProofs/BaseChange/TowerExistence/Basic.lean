import Gln.ArtinConjecture.AllFields.BaseChange.Main.Defs
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TowerMarkedPrimes
open ArtinSoluble Iwasawa ArtinAllFields ArtinAllFields.Fld ArtinAllFields.BaseChange₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S : F.Lev}

theorem res_mem_clKer (le : F' ≤ F) {g : F'.G} (hg : g ∈ clKer F'.G (S.above le).set) :
    Fld.res le g ∈ clKer F.G S.set := by
  have h := conj_mem_clKer_of (K := F.G) (L := F'.G) (S := S.set) (T := (S.above le).set) 1
    (fun x hx => by simpa using le hx) (fun w hw => (one_smul (𝔾 p) w) ▸ hw) g hg
  convert h using 1
  exact Subtype.ext (by simp [Fld.res]; rfl)

theorem comp_res_mem_homs {A : Type} [CommRing A] (le : F' ≤ F) {η : F.G → A} (h : η ∈ S.homs A) :
    η ∘ Fld.res le ∈ (S.above le).homs A :=
  ⟨fun a b => by simp only [Function.comp, map_mul, h.1], fun _ hk => h.2 _ (res_mem_clKer le hk)⟩

theorem q_eq_of_mem (le : F' ≤ F) {g : F.G} (hg : ↑g ∈ F'.G) (hσ : F.σ g ≠ 0) : F'.q = F.q := by
  obtain ⟨n, hn, hn'⟩ := F.q_spec'
  obtain ⟨n', hn1, hn2⟩ := F'.q_spec'
  have le1 : n ≤ n' := (hn2 n).1 fun x hx => (hn' n).2 le_rfl x (le hx)
  have le2 : n' ≤ n := by
    by_contra h
    refine hσ ((F.σ_eq_zero_iff g).2 ?_)
    rw [hn, Nat.cast_pow, ← pow_succ]
    exact (pow_dvd_pow _ (by omega)).trans ((hn2 n').2 le_rfl g.1 hg)
  rw [hn, hn1, le_antisymm le2 le1]

theorem dε_res (le : F' ≤ F) (h : F'.q = F.q) : F'.dε = F.dε ∘ Fld.res le := by
  funext g
  have e1 := F'.ε_eq g
  have e2 := F.ε_eq (Fld.res le g)
  rw [h] at e1
  have e3 : F.ε (Fld.res le g) = F'.ε g := rfl
  rw [e3] at e2
  exact mul_left_cancel₀ F.cast_q_ne_zero (add_left_cancel (e1.symm.trans e2))

theorem zetaMul_add_smul {f f' : F.G → ℤ_[p]} (h : S.IsFn f) (h' : S.IsFn f') (c : ℤ_[p]) :
    S.zetaMul (f + c • f') = S.zetaMul f + padicIntHom p S.Λ c * S.zetaMul f' := by
  unfold Lev.zetaMul
  rw [Lev.IsFn.int_add _ h (h'.smul c), Lev.IsFn.int_smul _ h']

theorem smoothOn_mono {𝔭 : Ideal S.Λ} {A B : Set (F.G → ℤ_[p])} (h : A ⊆ B) (hA : SmoothOn S 𝔭 A) : SmoothOn S 𝔭 B :=
  fun a b c k => hA a b c fun η hη => k η (h hη)

end ArtinAllFieldsProofs.TowerMarkedPrimes
