import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.RealTowers
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes
open ArtinSoluble ArtinAllFields.Gal Filter
open scoped Classical
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.AuxiliaryFields.GrunwaldWang₂
open ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]
open ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual
variable {K : LimitField p} {T : Finset ℕ} {n : ℕ}

theorem primeSet (K : Subgroup (𝔾 p)) (T : Finset ℕ) : IsPrimeSet K (above p T) :=
  ⟨fun g _ w ⟨l, hl, e⟩ => ⟨l, hl, by rw [Place.char_smul, e]⟩,
    (T.finite_toSet.image Germ.const).subset fun _ ⟨_, ⟨l, hl, e⟩, k⟩ => ⟨l, hl, e.symm.trans k⟩⟩

theorem exists_place (fx : IsFixedField K.toSubgroup) (T : Finset ℕ) (g : 𝔾 p) :
    ∃ w ∉ above p T, w.IsFixed ∧ w.I ≤ K.toSubgroup ∧ ∃ x ∈ K, w.IsFrob ⊤ (g * x) := by
  have o := FixedSeq.isOpen_comap fx
  obtain ⟨v, lt, hI, h⟩ := GQ.chebotarev o (toAbsoluteGalois p g) (T.sup id)
  obtain ⟨φ, hφ⟩ := v.exists_isFrob
  have ch : (Place.ofQ p v).char = .const v.char := Place.char_ofSeq _
  refine ⟨.ofQ p v, fun ⟨l, hl, e⟩ => lt.not_ge (Germ.const_inj.1 (e.symm.trans ch) ▸ Finset.le_sup (f := id) hl), ⟨_, ch⟩, fun x hx => ?_,
    g⁻¹ * ofAbsGaloisRat p φ, (FixedSeq.ofAbsGaloisRat_mem fx).1 (by simpa using inv_mem (h φ hφ)), ?_⟩
  · rw [Place.ofQ, Place.I_ofSeq] at hx
    have := Cheb.toAbsoluteGalois_mem_of_isClosed (Subgroup.isClosed_of_isOpen _ o) (.of_forall fun _ => hI v rfl) hx
    exact (FixedSeq.ofAbsGaloisRat_mem fx).1 this
  · rw [mul_inv_cancel_left]; exact Place.isFrob_top.2 (Place.isFrobQ_ofSeq fun _ => hφ)

theorem exists_ker (fx : IsFixedField K.toSubgroup) (T : Finset ℕ) {M : Type} [Monoid M] (f : K.toSubgroup →* M) (c : IsLocallyConstant f)
    (un : ∀ w ∉ above p T, ∀ g : K.toSubgroup, ↑g ∈ w.I → f g = 1) :
    ∃ L : LimitField p, IsFixedField L.toSubgroup ∧ ∀ x ∈ L, ∃ g, f g = 1 ∧ g.1 = x :=
  ⟨⟨f.ker.map K.toSubgroup.subtype, K.isOpen.isOpenMap_subtype_val _ (c.isOpen_fiber 1)⟩,
    isFixedField_of_unramOutside fx (primeSet _ T) (fun _ ⟨l, _, e⟩ => ⟨l, e⟩) fun w hw g hg => ⟨⟨g, hg.2⟩, un w hw _ hg.1, rfl⟩, fun _ h => h⟩

theorem exists_detect (odd : p ≠ 2) (fx : IsFixedField K.toSubgroup) (hp : p ∈ T) (h : Z1S (Aux.AuxiliaryPrimeExistence₃.mu K n) (above p T)) :
    ∀ᶠ V in atTop, (∀ w ∈ above p V \ above p T, h.1 ∈ B1 (Aux.AuxiliaryPrimeExistence₃.mu K n) w.D) → ∀ g : K.toSubgroup, Aux.epsMod p n g = 1 → h.1 g = 0 := by
  obtain ⟨h, h1, h2⟩ := h
  by_cases! z : ∀ g : K.toSubgroup, Aux.epsMod p n g = 1 → h g = 0; · exact .of_forall fun _ _ => z
  obtain ⟨g, g1, g0⟩ := z
  have un {w : Place p} (hw : w ∉ above p T) {g} (hg : g ∈ w.I) : Aux.epsMod p n g = 1 := by
    simp [Aux.AuxiliaryPrimeExistence₃.epsMod_apply, Place.eps_eq_one_of_mem_I (fun h => hw ⟨p, hp, h⟩) hg]
  obtain ⟨L, fL, k⟩ := exists_ker fx T ⟨⟨fun g => !![Aux.epsMod p n g, h g; 0, 1], by simp [Z1.map_one h1, Matrix.one_fin_two]⟩,
    by simp [Aux.AuxiliaryPrimeExistence₃.mu_cocycle h1, add_comm, -Subtype.forall]⟩ ((Aux.AuxiliaryPrimeExistence₃.locConst_epsMod n).comp₂ (Aux.AuxiliaryPrimeExistence₃.locConst h1.1) fun a b => !![a, b; 0, 1])
    fun w a g b => by simp [un a b, h2 w a g b, Matrix.one_fin_two]
  obtain ⟨w, hw, ⟨l, hl⟩, -, x, hx, fr⟩ := exists_place fL T g
  obtain ⟨x, e, rfl⟩ := k x hx
  obtain ⟨e1, e2⟩ : Aux.epsMod p n x = 1 ∧ h x = 0 := by simpa [Matrix.one_fin_two] using e
  filter_upwards [eventually_ge_atTop {l}] with V le b
  obtain ⟨m, hm⟩ := b w ⟨⟨l, le (Finset.mem_singleton_self l), hl⟩, hw⟩
  exact (g0 (by simpa [Aux.AuxiliaryPrimeExistence₃.mu_cocycle h1, e1, e2, g1] using hm (g * x) fr.mem_D)).elim

theorem exists_char (odd : p ≠ 2) (fx : IsFixedField K.toSubgroup) (cx : TotallyComplex K.toSubgroup) (hp : p ∈ T) {w} (hw : w ∈ above p T) (n : ℕ) :
    ∃ ψ : K.toSubgroup →ₜ* Multiplicative (ZMod (p ^ n)), (∀ g : K.toSubgroup, toAbsoluteGalois p g = 1 → ψ g = 1) ∧
      (∀ u ∈ above p T, (∀ g ∈ K, g • u ≠ w) → ∀ g : K.toSubgroup, ↑g ∈ u.D → ψ g = 1) ∧ ∃ g : K.toSubgroup, ↑g ∈ w.D ∧ ψ g = .ofAdd 1 := by
  have S := primeSet K.toSubgroup T
  have := finite_Z1S (Aux.AuxiliaryPrimeExistence₃.isDual (K := K) (n := n)).right S
  obtain ⟨V, det, le⟩ := ((eventually_all.2 (exists_detect (n := n) odd fx hp)).and (eventually_ge_atTop T)).exists
  obtain ⟨k, v, hv⟩ := S.exists_reps
  obtain ⟨j, a, ha, rfl⟩ := hv.surj w hw
  choose ν _ hν using fun i => Cheb.exists_unramChar K (v i)
  obtain ⟨χ, h, e⟩ := Aux.AuxiliaryPrimeExistence₃.extend_mod (n := n) cx ⟨S, fun _ h => ⟨p, hp, h⟩⟩ ((primeSet _ V).diff S.stable) Set.disjoint_sdiff_right hv (fun _ => .univ)
    (fun i => if i = j then (Aux.red p n).comp (ν i) else 1) fun h hh b _ i => pair_eq_zero_right Aux.AuxiliaryPrimeExistence₃.isPairing (Aux.AuxiliaryPrimeExistence₃.coc_mem_Z1_triv _) <| by
      obtain ⟨m, hm⟩ := Aux.coboundary_of_vanish odd ((Aux.epsMod p n).comp K.toSubgroup.subtype) (Aux.AuxiliaryPrimeExistence₃.mu_cocycle hh.1) (det ⟨h, hh⟩ b)
      exact ⟨m, fun g _ => by rw [Aux.AuxiliaryPrimeExistence₃.mu_apply]; exact hm g⟩
  rw [Set.union_diff_cancel (show above p T ⊆ above p V from fun _ ⟨l, a, b⟩ => ⟨l, le a, b⟩)] at h
  have lc := (Aux.AuxiliaryPrimeExistence₃.locConst h.1.1).comp Multiplicative.ofAdd
  let ψ : K.toSubgroup →ₜ* Multiplicative (ZMod (p ^ n)) := ⟨.mk' (fun g => .ofAdd (χ g)) fun a b => h.1.2 a b trivial trivial, lc.continuous⟩
  refine ⟨ψ, fun g hg => ?_, fun u hu ne g hg => ?_, ?_⟩
  · obtain ⟨L, fL, k⟩ := exists_ker fx V ψ.toMonoidHom lc h.2
    obtain ⟨x, a, b⟩ := k g (fL g hg)
    exact Subtype.ext b ▸ a
  · obtain ⟨i, b, hb, rfl⟩ := hv.surj u hu
    have := e i (⟨b, hb⟩⁻¹ * g * ⟨b, hb⟩) (Place.mem_D_smul.1 hg) trivial
    rw [if_neg fun k => ne (a * b⁻¹) (K.toSubgroup.mul_mem ha (inv_mem hb)) (by rw [k, mul_smul, inv_smul_smul])] at this
    replace : ψ (⟨b, hb⟩⁻¹ * g * ⟨b, hb⟩) = 1 := this
    rwa [map_mul, map_mul, map_inv, inv_mul_cancel_comm] at this
  · obtain ⟨φ, hφ⟩ := (v j).exists_isFrob K
    refine ⟨⟨a, ha⟩ * ⟨φ, hφ.mem⟩ * ⟨a, ha⟩⁻¹, Place.conj_mem_D_smul.2 hφ.mem_D, ?_⟩
    rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]
    refine congrArg Multiplicative.ofAdd ((e j _ hφ.mem_D trivial).trans ?_)
    rw [if_pos rfl]
    exact (congrArg (fun x => PadicInt.toZModPow n x.toAdd) (hν j ⟨φ, hφ.mem_D, hφ.mem⟩ hφ)).trans (map_one _)

theorem exists_psi (odd : p ≠ 2) (fx : IsFixedField K.toSubgroup) (cx : TotallyComplex K.toSubgroup) (hp : p ∈ T) {c} (hc : c ∉ K) (n : ℕ) :
    ∃ ψ : K.toSubgroup →ₜ* Multiplicative (ZMod (p ^ n)), (∀ g : K.toSubgroup, toAbsoluteGalois p g = 1 → ψ g = 1) ∧
      (∀ u ∈ above p T, ∀ g : K.toSubgroup, ↑g ∈ u.D → ψ g = 1) ∧ ∃ g, ψ g = .ofAdd 1 ∧ ∀ h, ψ ⟨c * g * c⁻¹, h⟩ = 1 := by
  obtain ⟨w, hw, ⟨l, hl⟩, hI, x, hx, fr⟩ := exists_place fx T 1
  rw [one_mul] at fr
  have hD : w.D ≤ K.toSubgroup := fun y hy => Place.IsFrob.D_le (K := ⊤) fr K.isClosed (fun _ k => hI k.1) hx ⟨hy, trivial⟩
  have m : w ∈ above p (insert l T) := ⟨l, by simp, hl⟩
  obtain ⟨ψ, a, b, g, hg, e⟩ := exists_char odd fx cx (Finset.mem_insert_of_mem hp) m n
  exact ⟨ψ, a, fun u h => b u (h.imp fun _ => .imp_left Finset.mem_insert_of_mem) fun g _ e => hw (e ▸ (primeSet ⊤ T).stable g trivial u h), g, e,
    fun h => b (c • w) ((primeSet ⊤ _).stable c trivial w m)
      (fun y hy e => hc ((K.toSubgroup.mul_mem_cancel_left hy).1 (hD ((mul_smul y c w).trans e)))) _ (Place.conj_mem_D_smul.2 hg)⟩

end ArtinAllFields.EF.LocalAtP.AuxiliaryFields.GrunwaldWang₂
