import Gln.ArtinConjecture.AllFields.BaseChange.Towers.KidaCongruence
import Gln.ArtinConjecture.AllFields.BaseChange.SelmerClasses.CorankOne
import Gln.ArtinConjecture.AllFields.BaseChange.Units.FullLevel
noncomputable section
namespace ArtinAllFields.BaseChange₃
open ArtinSoluble Iwasawa Fld
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T : F.Lev} {𝔭 : Ideal S.Λ} {w : Place p}
open AuxiliaryPrimeTowers

theorem IsSimple.up (h𝔭 : IsSimple S 𝔭) (h : S ≤ T) (hs : Spares S T 𝔭) : IsSimple T (𝔭.comap (down h)) := by
  have z := isZero_up h𝔭.1 h hs
  obtain ⟨Ω, _, _, x, rfl⟩ := exists_point 𝔭 h𝔭.prime h𝔭.p_mem
  obtain ⟨A, _, _, _, o⟩ := exists_over x
  obtain ⟨b, a, hb⟩ := (exists_gens o h𝔭.zeta_mem (by rwa [centre_field])).1
  obtain ⟨g, g', u⟩ := hb.prim
  obtain ⟨Q⟩ := nonempty_square T
  rw [RingHom.comap_ker] at z ⊢
  have e g : chi (x.comp (down h)) (id g) = chi x g := by simp
  refine (Q.simple_iff z).2 (adj_of_form (Q.det_eq z.zeta_mem) _ fun v hv (k : val (x.comp (down h)) Q.M.B v (g * g' * g⁻¹ * g'⁻¹) = 0) => ?_)
  obtain ⟨r, s, hr⟩ := hb.span _ _ ((Q.M.fam (o.down h) e hv).lower h)
  rw [hr, AuxiliaryPrimeTowers.map_comm, one_mul, sub_self, add_zero, u.mul_left_eq_zero] at k
  exact Q.M.eq_zero (o.down h) (ℓ := chi (x.comp (down h))) (fun _ => rfl) (fun w hw => free_iff.2 (by rw [centre_field]; exact z.free w hw.1))
    (strict_ne T) hv fun _ _ => by rw [hr, AuxiliaryPrimeTowers.map_comm, k]; ring

theorem isSimple_of_dzeta (h𝔭 : S.IsZero 𝔭) {η} (hη : η ∈ S.homs (ZMod p)) (h : S.zetaDifferential η ∉ 𝔭) : IsSimple S 𝔭 := by
  obtain ⟨Ω, _, _, x, rfl⟩ := exists_point 𝔭 h𝔭.prime h𝔭.p_mem
  obtain ⟨Q⟩ := nonempty_square S
  rw [Q.simple_iff h𝔭]
  contrapose! h
  have d (_ : Unit) := dir_up hη
  have := (Q.derivationCombination_eq h𝔭.zeta_mem d 1).1 ((derivationCombination_det d 1 x).trans (Finset.sum_eq_zero fun i _ => mul_eq_zero_of_left (h _ _) _))
  exact (zetaMul_eq x (d ()).fn).trans (by simpa [derivationCombination] using this)

theorem isSimple_of_zetaMul (h𝔭 : S.IsZero 𝔭) {η} (hη : η ∈ S.homs ℤ_[p]) (h : S.zetaMul η ∉ 𝔭) : IsSimple S 𝔭 :=
  isSimple_of_dzeta h𝔭 (dir_hom hη).mem ((dzeta_bar_mem h𝔭.p_mem hη).not.2 h)

theorem isSimple_of_isLink (h𝔭 : S.IsLink 𝔭) : IsSimple S 𝔭 := by
  obtain ⟨η, a, η', b, k⟩ := h𝔭.exists_minor
  by_contra n
  exact k (sub_mem (𝔭.mul_mem_right _ (not_not.1 (mt (isSimple_of_zetaMul h𝔭.1 a) n))) (𝔭.mul_mem_right _ (not_not.1 (mt (isSimple_of_zetaMul h𝔭.1 b) n))))

theorem zeta_mem_of_collides (hS : ∃ v ∈ S, v ∉ pPlaces p) [𝔭.IsPrime] (hp : (p : S.Λ) ∈ 𝔭) (hw : w ∈ S) (h : S.Collides 𝔭 w) :
    S.zeta ∈ 𝔭 := by
  obtain ⟨Ω, _, _, x, rfl⟩ := exists_point 𝔭 ‹_› hp
  obtain ⟨Q⟩ := nonempty_square S
  let _ := x.toAlgebra
  obtain ⟨u, P⟩ := Q.pres
  obtain ⟨u', P'⟩ := Q.pres'
  have r := C.isRep_universalChar ℤ_[p] S.isLevel
  have b := IsBalanced.xi F.le S.isLevel
  rw [collides_ker] at h
  refine (Q.det.map x).eq_zero_iff.2 ((x.map_det _).trans ?_)
  have key w hw := det_of_collision (S := S) (w := w) (ℓ := chi x) (r.base Ω)
    (fun g => by rw [MatRep.map_apply, Matrix.map_apply, MatRep.ofChar_apply]; rfl) b.isPrimeSet hw (P.base_symbol Ω)
  by_cases! t : ∀ g, chi x g = 1
  · obtain ⟨v, hv, nv⟩ := hS
    obtain ⟨v', hv'⟩ := E.nonempty_Pbar
    exact key v ⟨hv, fun k => nv (E.P_subset k)⟩ (fun g _ => t g) (.inr ⟨v', b.lower hv', fun e => nv (e.symm.trans hv'.1)⟩)
  by_cases hP : w ∈ E.P
  · obtain ⟨g, hg⟩ := t
    exact (Matrix.det_transpose _).symm.trans (det_of_collision (S := S) (ℓ := AuxiliaryPrimeTowers.inv (chi x)) ((r.tate S.isLevel.pPlaces_subset).base Ω) (map_tate_urep_eq_chi_inv x)
      (E.isPrimeSet_P F.le) hP (P'.base_symbol Ω) (fun g k => h _ (w.D.inv_mem k)) (.inl ⟨g⁻¹, by rwa [AuxiliaryPrimeTowers.inv_apply, inv_inv]⟩))
  · exact key w ⟨hw, hP⟩ h (.inl t)

theorem exists_deep (hS : S.Full) : ∃ w ∈ S, w.IsDeep F.G := by
  classical
  obtain ⟨v, hv⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt (UnitsAndCharacters.d_lt_card hS))
  rw [Finset.mem_filter, S.mem_primes] at hv
  exact ⟨_, hv⟩

variable {ψ : F.G → ℤ_[p]} {ψ' : F'.G → ℤ_[p]} {n : ℕ}

theorem IsLayer.zeta_mem (h : IsLayer ψ n ψ') (hψ : ψ ∈ S.homs ℤ_[p]) (h0 : bar ψ ≠ 0) [𝔭.IsPrime] (hp : (p : S.Λ) ∈ 𝔭) :
    (S.above h.le).zeta ∈ 𝔭.comap (norm S h.le) ↔ S.zeta ∈ 𝔭 := by
  have one {F : Fld E} (S : F.Lev) : S.zetaMul (fun _ => 1) = S.zeta := (Lev.int_one _).trans (Pt.aug_taylor ..)
  simpa [one] using h.order hψ h0 hp 1

theorem IsLayer.isSimple (h : IsLayer ψ n ψ') (hψ : ψ ∈ S.homs ℤ_[p]) (h𝔭 : S.IsZero 𝔭) (ht : S.zetaMul ψ ∉ 𝔭) :
    IsSimple _ (𝔭.comap (norm S h.le)) ∧ (S.above h.le).zetaMul ψ' ∉ 𝔭.comap (norm S h.le) ∧
      (0 < n → ∀ η ∈ S.homs (ZMod p), (S.above h.le).zetaDifferential (η ∘ Fld.res h.le) ∈ 𝔭.comap (norm S h.le)) := by
  have := h𝔭.prime
  obtain ⟨Ω, _, _, x, rfl⟩ := exists_point 𝔭 h𝔭.prime h𝔭.p_mem
  have h0 : bar ψ ≠ 0 := fun e => ht (by
    rw [RingHom.mem_ker, zetaMul_eq x (dir_hom hψ).fn, derivative_congr x (dir_hom hψ).fn (Lev.isFn_one.smul 0) (e.trans (funext fun _ => by simp [bar])),
      dv_smul_left _ Lev.isFn_one]; simp)
  obtain ⟨hψ', -, g, un, ix⟩ := h.spec hψ h0
  have z := (h.zeta_mem hψ h0 h𝔭.p_mem).2 h𝔭.zeta_mem
  have t : (S.above h.le).zetaMul ψ' ∉ (RingHom.ker x).comap (norm S h.le) := fun k => ht (by
    simpa only [Ring.choose_one_right] using (h.order hψ h0 h𝔭.p_mem 2).1 (fun j hj => by
      interval_cases j
      · simp only [Ring.choose_zero_right]; convert z; exact (Lev.int_one _).trans (Pt.aug_taylor ..)
      · simpa only [Ring.choose_one_right] using k) 1 one_lt_two)
  refine ⟨isSimple_of_zetaMul ⟨inferInstance, by simp, fun w hw => (collides_norm h𝔭.p_mem _).not.2 (h𝔭.free w hw), z⟩ hψ' t, t, fun hn η hη => ?_⟩
  refine (zetaMul_eq (x.comp (norm S h.le)) (dir_up (res_mem h.le hη)).fn).trans ((dv_comp_norm x h.le (dir_up hη).fn _).trans ?_)
  obtain ⟨y, y1, y2⟩ := exists_dual (fun _ : Unit => dir_up hη) 1 x
  obtain ⟨u, c, hc⟩ := kida h.le g un
  have : (y (norm S h.le (S.above h.le).zeta)).snd = 0 := by
    rw [sub_eq_iff_eq_add.1 hc, ix]; simp [y1, show x _ = 0 from h𝔭.zeta_mem, hn.ne', NeZero.ne p]
  simpa [y2, derivationCombination] using this

theorem isPlain_of_isZero {𝔭 : Ideal S.Λ} (hS : S.Full) (h : S.IsZero 𝔭) : IsPlain S 𝔭 :=
  let ⟨w, a, b⟩ := exists_deep hS
  ⟨h.prime, h.p_mem, by_contra fun k => h.free w a fun g hg => not_not.1 fun n => k ⟨g, b.2 ⟨hg, g.2⟩, n⟩⟩

end ArtinAllFields.BaseChange₃
