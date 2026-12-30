import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Bounds.Basic
namespace ArtinSoluble.R.Iota
open Bounds
open DiscreteCohomology Setting
variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {A V : Type} [CommRing A] [AddCommGroup V] [Module A V]
  {T : D.Tower} {ρ : Representation A D.GK V} {B B' L : D.Layer} {h h' : D.GK → V}
  {lam : ℤ_[p]ˣ} {𝔫 : Ideal A} (I : Iota T lam 𝔫 ρ) {ψ ψ' : D.GK → A ⧸ 𝔫} {W : Submodule A V}

include I in
theorem torsion (v : V) : p • v = 0 := by rw [← Nat.cast_smul_eq_nsmul A]; exact I.kills _ I.p_mem v

theorem sub (r : I.rel B h ψ) (r' : I.rel B h' ψ') : I.rel B (h - h') (ψ - ψ') := by
  simpa [sub_eq_add_neg] using I.add r (I.smul (-1) r')

theorem unique (r : I.rel B h ψ) (r' : I.rel B h' ψ') (e : ∀ g : D.GK, (g : 𝔾 p) ∈ B.U → h g = h' g)
    (g : D.GK) (hB : (g : 𝔾 p) ∈ B.U) (h1 : (g : 𝔾 p) ∈ D.K1) : ψ g = ψ' g :=
  sub_eq_zero.1 (I.eq_zero (I.congr (I.sub r r') (fun g hg => sub_eq_zero.2 (e g hg)) fun _ _ _ => rfl) g hB h1)

theorem exists_root (lam : ℤ_[p]ˣ) (B : D.Layer) (n : ℕ) (g : D.GK) (hg : (g : 𝔾 p) ∈ D.K1) :
    ∃ l m : ℕ, (p : ℤ_[p]) ^ n ∣ lam - l ∧ B.toGal g = B.toGal (g ^ m) ^ l := by
  have hl := Ideal.mem_span_singleton.1 (PadicInt.appr_spec (n + 1) (lam : ℤ_[p]))
  generalize PadicInt.appr (lam : ℤ_[p]) (n + 1) = l at hl
  have hc : p.Coprime l := hp.out.coprime_iff_not_dvd.2 fun hd => PadicInt.p_nonunit (isUnit_of_dvd_unit
    ((dvd_sub_left (Nat.cast_dvd_cast hd)).1 ((dvd_pow_self _ n.succ_ne_zero).trans hl)) lam.isUnit)
  obtain ⟨k, hk⟩ := Bounds.pow_mem B
  have ho : orderOf (B.toGal g) ∣ p ^ k := orderOf_dvd_of_pow_eq_one (by
    rw [← map_pow]; exact B.toGal_eq_one.2 (hk _ (D.K1_le_Kω hg)))
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime ((hc.symm.pow_right k).coprime_dvd_right ho)
  exact ⟨l, m, (pow_dvd_pow _ n.le_succ).trans hl, by rw [map_pow, pow_right_comm, hm]⟩

theorem conj_inv (r : I.rel B h ψ) (g : D.GK) (hg : (g : 𝔾 p) ∈ D.K1) :
    ∃ m : ℕ, I.rel B (fun x => ρ g (h (g⁻¹ * x * g))) fun x => ψ ((g ^ m)⁻¹ * x * g ^ m) :=
  let ⟨n, hn⟩ := I.conj r
  let ⟨l, m, hl, e⟩ := exists_root lam B n g hg
  ⟨m, hn l hl _ _ (D.K1.pow_mem hg m) e⟩

structure Large (W : Submodule A V) (B L : D.Layer) : Prop where
  isOver : T.Over B L
  fixed : W ≤ Z0 ρ L.U
  stable : ∀ g, ∀ v ∈ W, ρ g v ∈ W
  coboundary : ∀ v ∈ W, I.rel B (fun g => ρ g v - v) 0
  total : ∀ B' ≤ B, T.Bot B' → ∀ h ∈ Z1p ρ B'.U, (∀ g, h g ∈ W) → ∃ ψ, I.rel B' h ψ

theorem exists_large {s : Set V} (hs : s.Finite) : ∃ W B L, I.Large W B L ∧ s ⊆ W :=
  let ⟨W, B, L, a, b, c, d, e, f⟩ := I.large hs.toFinset
  ⟨W, B, L, ⟨a, c, d, e, f⟩, fun v hv => b v (hs.mem_toFinset.2 hv)⟩

variable {I}

theorem Large.anti (hW : I.Large W B L) (hB : T.Bot B') (l : B' ≤ B) : I.Large W B' (L ⊓ B') :=
  ⟨hW.isOver.mono hB l, hW.fixed.trans (Z0_anti fun _ hg => hg.1), hW.stable, fun v hv => I.anti (hW.coboundary v hv) hB l,
    fun B'' l' => hW.total B'' (l'.trans l)⟩

theorem Large.trivial_at (hW : I.Large W B L) (r : I.rel B h ψ) (hv : ∀ g, h g ∈ W) {w : Place p} (hw : T.New B w)
    (h0 : ∀ v ∈ w.prime D.Kc, ∃ m ∈ W, ∀ g : D.GK, (g : 𝔾 p) ∈ v.D → (g : 𝔾 p) ∈ B.U → h g = ρ g m - m)
    {v : Place p} (hvw : v ∈ w.prime D.Kc) (x : D.GK) (hxD : (x : 𝔾 p) ∈ v.D) (hxB : (x : 𝔾 p) ∈ B.U)
    (hx1 : (x : 𝔾 p) ∈ D.K1) : ψ x = 0 := by
  let ρW := ρ.subrepresentation W hW.stable
  have hpW (m : W) : p • m = 0 := Subtype.ext (I.torsion m.1)
  have hM : T.IsModule ρW := ⟨fun m => ⟨1, by simpa using hpW m⟩, fun m => ⟨L, hW.isOver.mem, fun g hg => Subtype.ext (hW.fixed m.2 g hg)⟩⟩
  have hh := I.cocycle r
  obtain ⟨B', hB', k, hk, H⟩ := hM.exists_sub_one hpW hW.isOver.bot
    (fun v hv g hg m => Subtype.ext (hW.fixed m.2 g (hW.isOver.unram v hv hg))) hw (h := fun g => ⟨h g, hv g⟩)
    ⟨⟨hh.1.1.imp fun U hU a u h1 h2 h3 => Subtype.ext (hU a u h1 h2 h3), fun a b ha hb => Subtype.ext (hh.1.2 a b ha hb)⟩,
      fun w hw g h1 h2 => Subtype.ext (hh.2 w hw g h1 h2)⟩
    (fun v hv => let ⟨m, hm, e⟩ := h0 v hv; ⟨⟨m, hm⟩, fun g hg => Subtype.ext (e g hg.1 hg.2)⟩)
  obtain ⟨H1, τ, hτ, m, hm⟩ := H v hvw
  obtain ⟨t, ht, hxt⟩ := H1 x ⟨hxD, hxB⟩
  lift t to D.GK using B.le_K ht.2
  have hvp : v ∉ pPlaces p := by obtain ⟨d, -, rfl⟩ := hvw; simpa using hw.good.1
  have hI1 (g : D.GK) (hg : (g : 𝔾 p) ∈ v.I) : (g : 𝔾 p) ∈ D.K1 := D.K1_unram v ⟨hg, D.K_le_F g.2⟩
  obtain ⟨κ, rk⟩ := hW.total B' hB'.le hB'.bot (fun g => k g)
    ⟨⟨hk.1.1.comp₂ hk.1.1 fun a _ => a.1, fun a b ha hb => congrArg Subtype.val (hk.1.2 a b ha hb)⟩,
      fun w hw g h1 h2 => congrArg Subtype.val (hk.2 w hw g h1 h2)⟩ fun g => (k g).2
  obtain ⟨n, rτ⟩ := I.conj_inv rk τ (hI1 τ hτ.1)
  have hy1 : ((x * t : D.GK) : 𝔾 p) ∈ D.K1 := D.K1.mul_mem hx1 (hI1 t ht.1)
  have e := I.unique (I.sub (I.sub rτ rk) (I.anti r hB'.bot hB'.le)) (I.anti (hW.coboundary m m.2) hB'.bot hB'.le)
    (fun g hg => congrArg Subtype.val (hm g hg)) (x * t) hxt hy1
  have e1 : ψ (x * t) = ψ x := by
    rw [(I.char r).1.2 x t ⟨hxB, hx1⟩ ⟨ht.2, hI1 t ht.1⟩, (I.char r).2 v hvp t ht.1 ⟨ht.2, hI1 t ht.1⟩]; simp
  have e2 (g y : D.GK) (hg : (g : 𝔾 p) ∈ v.D) (hy : (y : 𝔾 p) ∈ v.D) (hyB : (y : 𝔾 p) ∈ B'.U) (hy1 : (y : 𝔾 p) ∈ D.K1) :
      κ (g * y * g⁻¹) = κ y := by
    have c1 : ((g * y * g⁻¹ * y⁻¹ : D.GK) : 𝔾 p) ∈ v.I := Place.commutator_mem_I hg hy
    have c2 := And.intro (hB'.bot.bottom.isAnticyclotomic.abelian g g.2 y y.2) (hI1 _ c1)
    simpa [(I.char rk).2 v hvp _ c1 c2] using (I.char rk).1.2 (g * y * g⁻¹ * y⁻¹) y c2 ⟨hyB, hy1⟩
  have e3 := e2 (τ ^ n)⁻¹ (x * t) (v.D.inv_mem (v.D.pow_mem (v.I_le_D hτ.1) n)) (v.D.mul_mem hxD (v.I_le_D ht.1)) hxt hy1
  rw [inv_inv] at e3
  simpa [e1, e3] using e

theorem Large.loc (hW : I.Large W B L) (r : I.rel B h ψ) (hv : ∀ g, h g ∈ W) (x : D.GK) (hxB : (x : 𝔾 p) ∈ B.U)
    (hx1 : (x : 𝔾 p) ∈ D.K1)
    (h0 : ∀ d (hd : d ∈ D.Kc), ∃ m ∈ W, h (D.conjGaloisGroupK d (D.basicData_Kc_le_F hd) x) = ρ (D.conjGaloisGroupK d (D.basicData_Kc_le_F hd) x) m - m) : ψ x = 0 := by
  obtain ⟨Z, hZK, hZ⟩ := exists_zeros B.U (I.cocycle r).1
  obtain ⟨Z', -, hZ'⟩ := exists_zeros (B.U ⊓ D.K1) (I.char r).1
  obtain ⟨U, hU, hUn⟩ := LimitField.exists_normal_le (Z ⊓ Z' ⊓ L.U)
  obtain ⟨w, φ, hw, hφ, hxφ, hI⟩ := exists_new T B x.2 U
  lift φ to D.GK using hφ.1
  obtain ⟨u, rfl⟩ := mul_left_surjective x φ
  have hu : (u : 𝔾 p) ∈ U := by simpa using hxφ
  have hu' := (hZ' u).1 (hU hu).1.2
  suffices ψ (x * u) = 0 by simpa [(I.char r).1.2 x u ⟨hxB, hx1⟩ hu'.1, hu'.2] using this
  refine hW.trivial_at r hv hw ?_ (w.mem_prime_self _) _ hφ.mem_D (B.U.mul_mem hxB hu'.1.1) (D.K1.mul_mem hx1 hu'.1.2)
  rintro _ ⟨d, hd, rfl⟩
  obtain ⟨m, hm, e⟩ := h0 d hd
  obtain ⟨Y, -, hY⟩ := exists_zeros B.U (I.cocycle (I.sub r (hW.coboundary m hm))).1
  have hUY : U ≤ Y := fun g hg => by
    lift g to D.GK using hZK (hU hg).1.1
    have := (hZ g).1 (hU hg).1.1
    exact (hY g).2 ⟨this.1, by simp [this.2, hW.fixed hm g (hU hg).2]⟩
  have hφ' := hφ.conj (L := D.K) (g := d) fun y => ⟨fun hy => by
    simpa [mul_assoc] using D.conj_mem_K (D.F.inv_mem (D.basicData_Kc_le_F hd)) hy, D.conj_mem_K (D.basicData_Kc_le_F hd)⟩
  have := hφ'.D_le (H := Y) Y.isClosed (fun g hg => hUY (hI d hg.1)) (by
    simpa using Y.mul_mem ((hY (D.conjGaloisGroupK d (D.basicData_Kc_le_F hd) x)).2 ⟨B.conj_mem d hd x hxB, sub_eq_zero.2 e⟩)
      (hUY (hUn.conj_mem _ hu d)))
  exact ⟨m, hm, fun g hg _ => sub_eq_zero.1 ((hY g).1 (this ⟨hg, g.2⟩)).2⟩

end ArtinSoluble.R.Iota
