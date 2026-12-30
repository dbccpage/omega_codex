import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Unit
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.FiniteOrderValues

noncomputable section
namespace ArtinSoluble.C.Mix.Wt0
open Iwasawa System Expansion PowerSeries Finset
open PadicHodge (Qp)

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T U : Set (Place p)} {w : Place p}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Coef p W] {fr : Frame t K}
  {χ₀ : Z.Twist K} {u₀ : 𝕌 p} {F Δ : ∀ T, fr.Form T W} {d : ∀ T, Iwasawa W (Cl K.toSubgroup T)}

theorem along_smul {F : fr.Form T W} {x : Iwasawa W (Cl K.toSubgroup T)} {f : _ →ₐ[W] 𝕌 p} {l c} (h : ser f l x = PowerSeries.C (f x)) :
    along (x • F) f c l = PowerSeries.C (f x) * along F f c l := by
  ext n; simp [along, h, Gal.app_mul]

theorem ratio_aux {a b u x y : 𝕌 p} (n : b ≠ 0) : u * a * x = a / b * (u * b * x) ∧ 1 * (a * y) = a / b * (b * y) := by
  constructor <;> field_simp

theorem cancel_aux {c z q u x : (𝕌 p)⟦X⟧} (u0 : u₀ ≠ 0) (c0 : c ≠ 0) (e : PowerSeries.C u₀ * c * z = q * (c * (u * x))) :
    z = x * (PowerSeries.C u₀⁻¹ * u * q) := mul_left_cancel₀ c0 (by
  have : PowerSeries.C u₀⁻¹ * PowerSeries.C u₀ = 1 := by rw [← map_mul, inv_mul_cancel₀ u0, map_one]
  linear_combination PowerSeries.C u₀⁻¹ * e - c * z * this)

set_option maxHeartbeats 800000 in
theorem Setup.C9_3 (E : Setup S W fr u₀) (hΔ : AllXi Δ) (cr : Cross t K S U W 1) (hU : IsLevel K U) (dU : ∀ w ∈ U \ pPlaces p, w.IsDeep K)
    (hF : IsZ S u₀ F d) (h : IsPt S χ₀) (fin : IsOfFinOrder χ₀) (ram : ∀ w ∈ S \ pPlaces p, ¬ w.IsDeep K → ¬ TrivOn (up χ₀) w.I) :
    HasEq True χ₀ (F S) (d S • Δ S) := by
  have H := E.H
  have hS := E.wide.level
  obtain ⟨U₃, l₃, m, h3, hl₃, d3, mS, two⟩ := exists_two_dirs H.odd H.good E.le hS
  have l1 : l₃ ≠ 1 := by rintro rfl; obtain ⟨g, _, -, -, e, -⟩ := two _ (.inl rfl); simpa using e.symm
  obtain ⟨T₁, k1, am, d1⟩ := H.exists_ample E.le (hS.union h3.level.toIsPrimeSet)
  obtain ⟨k1, k3⟩ := Set.union_subset_iff.1 k1
  replace d1 : ∀ w ∈ T₁ \ S, w.IsDeep K := fun w hw => by_contra fun n =>
    n (d1 w ⟨hw.1, fun e => e.elim hw.2 fun e => n (d3 w ⟨e, fun e => hw.2 (hS.pPlaces_subset e)⟩)⟩)
  obtain ⟨n, hn⟩ := (h.isCh hS fin).orderOf_eq
  obtain ⟨ν, ν2, ν1⟩ := exists_char p (𝕌 p) (n + 1)
  have full := fun g => twist_order (g := g) hn n.lt_succ_self m ν1 ν2
  have chν : IsCh U₃ (chr m ν) := .of_cl h3.level _ fun _ => ν1 _
  have ch := ((h.isCh hS fin).mono am.level k1).mul (chν.mono am.level k3)
  have eq : ∀ g, m (toCl _ U₃ g) = 1 → (up χ₀ * chr m ν) g = up χ₀ g := fun g e => by simp [chr, e]
  generalize up χ₀ * chr m ν = χ at full ch eq
  have ad : Adm t χ := ⟨fun k => by obtain ⟨_, g, -, -, -, -, e⟩ := two _ (.inl rfl); exact (full g e).1 (by simp [k]),
    fun D hD => by obtain ⟨_, g, -, a, -, -, e⟩ := two D hD; exact ⟨g, a, (full g e).2.1⟩⟩
  have lev : Lev t T₁ χ := ⟨⟨ch, E.le, (wide_mono E.wide am.level k1).et⟩, fun w hw e => d1 w ⟨hw.1, fun k =>
    (mS w k).elim fun g a => (full g a.2).1 (e g a.1)⟩, dir_mono le_rfl k3 ⟨l₃, hl₃, l1⟩⟩
  obtain ⟨T', T, r, k', dT, sp, nr, lz, lx⟩ := H.class_number W ad lev
  have kT := k'.trans sp.subset
  have k := k1.trans kT
  have hT := sp.level
  have st : ∀ {S T}, Steps t K S T → IsLevel K.toSubgroup S → Chain K.toSubgroup S T := fun s => by
    induction s with
    | refl => exact fun _ => .refl _
    | step hw hφ _ ne _ ih => exact fun h => .step h hw hφ ne (ih (h.union (Place.isPrimeSet_prime _ _)))
  refine E.descend hΔ hF ((am.chain hS k1).trans (st (sp.steps _ k' am.level lev.dir) am.level)) le_rfl h fin ?_
  have aT := fun i => at_of lev.toAt ((ch.pow i).mono hT kT) kT
  obtain ⟨l, ne⟩ := not_forall.1 (mt PolyFn.ext ((prod_ne_zero_iff (s := gens χ)).2 fun i hi => (sp.prime (χ ^ i) ⟨i, hi, rfl⟩).ne_zero))
  replace lz := (Rep.prod _ fun i => rep_gm H.germs (aT i)).lead lz l
  replace lx := (Rep.prod _ fun i => rep_gm (isGerms_xiGerms W H.odd H.good) (aT i)).lead lx l
  rw [map_zero] at ne
  rw [map_mul, AlgHom.commutes] at lz
  choose ψ hψ fψ eψ using fun i => exists_up (aT i).toIsCh
  choose α αD α1 using fun i => mS _ (hS.pPlaces_subset (E.place i))
  choose β βD β1 using fun i => exists_eps K (E.place i)
  obtain ⟨N, F', hF'⟩ := E.zeta α β fun i => ⟨αD i, βD i⟩
  have d0 : ∀ i ∈ gens χ, ev T W (ψ i) (fr.den W α β T ^ N) ≠ 0 := fun i hi => by
    rw [map_pow, Frame.den, map_prod]
    refine pow_ne_zero _ (prod_ne_zero_iff.2 fun j _ => ?_)
    simp only [map_mul, map_sub, map_one, (hψ i).ev_of hT, eψ, AlgHom.commutes, Coef.zp, mul_ne_zero_iff, sub_ne_zero]
    exact ⟨fun e => (full _ (α1 j)).1 ((ch.pow_iff (mem_filter.1 hi).2 _).1 (Units.ext e)), fun e => β1 j _ (ch.pow i).orderOf_pos.ne'
      (padic_injective (Z.ofZp p) (by rw [map_pow, ← e, ← Units.val_pow_eq_pow_val, apply_pow_orderOf]; simp))⟩
  have arc : ∀ i ∈ gens χ, ∃ q, thetaZeroGerms t K T (χ ^ i) l = xiGerms t W K T (χ ^ i) l * q ∧ ‖constantCoeff q‖ ≤ 1 ∧
      (‖constantCoeff q‖ = 1 → HasEq True (ψ i) (F' T) (fr.den W α β T ^ N • Δ T)) := fun i hi => by
    obtain ⟨𝔽, _, tw, b, G⟩ := E.gen hT k (hψ i) (fψ i)
    obtain ⟨c, a⟩ := G.exists_fin G.pt G.fin
    obtain ⟨_, nu, sim⟩ := (hΔ T hT (aT i).et).sim H.odd H.good (aT i) (c := c) (by rw [← eψ]; exact a.sen)
    obtain ⟨u, rfl, ex⟩ := sim l l.2
    rw [← (aT i).toIsCh.eq_pt (ev T W (ψ i)) (by rw [← eψ]; exact G.pt.ev_of hT)] at ex
    have cst := hF'.const T hT (ev T W (ψ i)) l l.2
    have := G.on_arc (hF'.form T hT k) (isForm_smul (E.form hΔ hT k) _) (E.C9_1 hΔ cr hU dU hF' hT k
      (fun w hw => by_contra fun n => n (dT w ⟨hw.1, fun e => n (d1 w ⟨e, hw.2⟩)⟩)) G.pt G.fin fun w hw n e => ram w hw n fun g hg => by
        rw [← eq g (by rw [Z.unrOut_toCl w (fun a => n (d3 w ⟨a, hw.2⟩)) g hg, map_one]), ← ch.pow_iff (mem_filter.1 hi).2, ← eψ, e g hg]) a l.2
    rw [along_smul cst, ex, along_eq_thetaZeroGerms H.good E.le hT (H.zero ⟨.one hT, E.le, (aT i).et⟩) (hF'.val T hT k) a l.2, cst, eψ] at this
    have c0 := (map_ne_zero PowerSeries.C).2 (d0 i hi)
    obtain ⟨q, e, n⟩ := this (mul_ne_zero c0 (mul_ne_zero (ne_zero_of_map (ne_of_norm nu)) fun z => ne (by
      rw [← lx.coeff, prod_eq_zero hi z, map_zero])))
    exact ⟨_, cancel_aux (ne_of_norm hF'.norm) c0 e, by
      rwa [map_mul, map_mul, constantCoeff_C, norm_mul, norm_mul, norm_inv, hF'.norm, nu, inv_one, one_mul, one_mul]⟩
  choose! q e le un using arc
  rw [prod_congr rfl e, prod_mul_distrib] at lz
  obtain rfl : r = _ := mul_right_cancel₀ ne ((lz.unique (lx.mul (.zero _))).trans (mul_comm _ _))
  have one := ad.one_mem ch
  rw [map_prod, norm_prod, ← mul_prod_erase _ _ one] at nr
  obtain ⟨μ, mo, hu, root⟩ := un 1 one ((le 1 one).antisymm (nr.ge.trans
    (mul_le_of_le_one_right (norm_nonneg _) (prod_le_one₀ (fun _ _ => norm_nonneg _) fun i hi => le i (mem_of_mem_erase hi)))))
  have br : OnBranch T χ₀ (ψ 1) := ⟨hψ 1, fun g hg => Units.map_injective (f := (emb (p := p)).toMonoidHom) emb.injective (show up _ g = up _ g by
    rw [eψ, pow_one χ, eq g (by simpa using ((m.comp (Cl.map le_rfl (k3.trans kT))).toMonoidHom.isOfFinOrder hg).eq_one')])⟩
  obtain ⟨𝔽, _, tw, b, G⟩ := E.gen hT k (pt_mono h k) fin
  refine G.transfer (hF.form T hT k) (isForm_smul (E.form hΔ hT k) _) hT le_rfl
    ⟨μ, mo, hu, fun I χ c a => root I χ c ⟨a.toIsPt, fun g hg => (a.eq g hg).trans (br.eq g hg).symm⟩⟩
    (fun z => d0 1 one (G.eq_zero.1 z _ br (fψ 1))) isUnit_one fun χ c a n => ⟨ev T W χ (d T) / ev T W χ (fr.den W α β T ^ N), ?_⟩
  rw [val_smul, val_smul, hF.val T hT k χ c a, hF'.val T hT k χ c a, map_one]
  exact ratio_aux n

end Wt0

open Wt0 Iwasawa System
variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T U : Set (Place p)} {w : Place p}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Coef p W] {fr : Frame t K}
  {z : P.Roots p} {u : (GQ → ℤ) → ℂ_[p]} {T₀ : Set (Place p)}

variable (W fr z u T₀) in
structure Imports : Prop where
  odd : p ≠ 2
  good : t.Good
  le : t.Over K
  fixed : IsFixedField K.toSubgroup
  mu : ∀ g ∈ K, (p : ℤ_[p]) ∣ eps p g - 1
  cochains : Zeta.HasCochains t
  uniform : Zeta.ValUniform t
  zeta : fr.HasZeta z W u T₀
  spreads : Spreads W fr

theorem Imports.isZ (I : Imports W fr z u T₀) (wide : Wide t K S) {a b : Fin fr.n → K.toSubgroup}
    (loc : ∀ i, ↑(a i) ∈ (fr.place i).D ∧ ↑(b i) ∈ (fr.place i).D) {N : ℕ} {F : ∀ T, fr.Form T W}
    (h : ∀ T, IsLevel K.toSubgroup T → S ⊆ T → fr.IsZeta z u (fr.den W a b T ^ N) (F T)) :
    IsZ S (algebraMap ℂ_[p] _ (u 0)) (fun T => fr.den W a b T • F T) fun T => fr.den W a b T ^ (N + 1) := by
  have low : ∀ S T (k : S ⊆ T), lower K.toSubgroup W k (fr.den W a b T ^ (N + 1)) = fr.den W a b S ^ (N + 1) := by simp [Frame.den]
  have v : ∀ T, IsLevel K.toSubgroup T → S ⊆ T → ∀ χ c, Fin0 T fr χ c → val (fr.den W a b T • F T) χ c =
      algebraMap ℂ_[p] _ (u 0) * ev T W χ (fr.den W a b T ^ (N + 1)) * t.zero K T fun g => up χ g := fun T hT k χ c x => by
    have et := (wide_mono wide hT k).et
    rw [Wt0.val_smul]
    by_cases n : ev T W χ (fr.den W a b T) = 0
    · simp [n]
    rw [(h T hT k).at_zero I.zeta.unit I.good I.uniform (I.cochains.isZero I.good I.le hT (Set.diff_nonempty.1 et)) I.le I.fixed hT et
      x.toIsPt x.fin (by simp [n]) x.sen, map_pow, map_pow]; ring
  refine ⟨by simp [I.zeta.unit.norm], low, fun T hT f l hl => ?_, fun T hT k => isForm_smul (h T hT k).form _, v,
    fun T hT k w hw φ hφ => ⟨1, isUnit_one, fun χ c x => ?_⟩⟩
  · have := zpFinite hT
    simp [Frame.den, fun i => hl _ (fr.place_mem I.good I.le i) _ (loc i).1, fun i => hl _ (fr.place_mem I.good I.le i) _ (loc i).2]
  have hU := hT.union (w.isPrimeSet_prime K)
  have ch := x.toIsPt.isCh hT x.fin
  have ad := Zero.admissible (t := t) ch (one_mem _) (pow_orderOf_eq_one _) (φ := fun _ => 1) continuous_const
  simp only [mul_one] at ad
  rw [v T hT k χ c x, v _ hU (k.trans Set.subset_union_left) χ c (x.mono Set.subset_union_left), ← Wt0.ev_lower x.toIsPt hT hU Set.subset_union_left, low,
    I.cochains.zero_norm I.good I.le hT (Set.diff_nonempty.1 (wide_mono wide hT k).et) hw hφ ch.orderOf_pos ad.1 ad.2,
    show (fun g => (up χ g - up χ (φ * g) : 𝕌 p)) = (1 - up χ φ : 𝕌 p) • fun g => (up χ g : 𝕌 p) by ext; simp [sub_mul], map_smul]
  simp [x.toIsPt.ev_of hT]; ring

theorem Imports.setup (I : Imports W fr z u T₀) (wide : Wide t K S) (k : T₀ ⊆ S) : Setup S W fr (algebraMap ℂ_[p] _ (u 0)) :=
  ⟨input_of I.odd I.good I.cochains, I.le, I.mu, wide, I.spreads, fun a b loc => by
    obtain ⟨N, -, h⟩ := I.zeta.ex a b loc
    choose! F h using h
    exact ⟨_, _, I.isZ wide loc fun T hT k' => h T hT (k.trans k')⟩⟩

end ArtinSoluble.C.Mix
