import Gln.GaussianModel.ArthurParameters.ShtukaModuli.BallPoints

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier
open Matrix Cartan Word Chevalley Ground
open scoped MatrixGroups LaurentSeries PowerSeries
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground}
  [CommRing R] [Algebra 𝔊.k R] [IsReduced R] [CommRing S] [Algebra 𝔊.k S] [IsReduced S] {w : List C.Node} {𝔖 : Setup G 𝔊 w}

def deformedGallery {A : Type} [CommRing A] (μ : Gal A) (y : ℕ → A) : Gal A := fun j => μ j * SL2.lower (y j)

theorem gallery_map_bend {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (μ y) : (deformedGallery μ y).map f = deformedGallery (μ.map f) fun j => f (y j) := by
  funext j; simp [deformedGallery, Gal.map]

theorem conj_mem_I {Δ L : Type} [CommRing Δ] [CommRing L] [Algebra Δ L] {D : Disc Δ L} {c} {g h : GL n L} (b : D.Within c g) (mg : g ∈ G.scheme L)
    (mh : h ∈ G.scheme L) (deep : ∀ a b, (h.1 - 1) a b ∈ D.pow (2 * c + 1)) : g⁻¹ * h * g ∈ G.I D := by
  refine ⟨mul_mem (mul_mem (inv_mem mg) mh) mg, fun i j => ?_⟩
  rw [show (g⁻¹ * h * g).1 - 1 = g⁻¹.1 * (h.1 - 1) * g.1 by rw [mul_sub, sub_mul, mul_one, g.inv_mul]; rfl, mul_apply]
  refine sum_mem fun l _ => D.mul_mem (j := c + 1) ?_ (b.1 l j) (by dsimp only; split <;> omega)
  rw [mul_apply]; exact sum_mem fun k _ => D.mul_mem (b.2 i k) (deep k l)

theorem exists_chain_bend_mem_I_loop {R k : Type} [CommRing R] [Field k] (π : R →+* k) (unit : ∀ c, π c ≠ 0 → IsUnit c) (μ ν : Gal R⟦X⟧) {h} (m : h ∈ G.I (loop R)) {d}
    (l : d ≤ w.length) (near : ∀ j ≤ w.length, GeneralLinearGroup.map (Loop.map π) ((h * G.chain (loop R) w μ j)⁻¹ * G.chain (loop R) w ν j) ∈ G.I (loop k)) :
    ∃ y : ℕ → R, (∀ j, π (y j) = 0) ∧ ∀ j ≤ d, (h * G.chain (loop R) w μ j)⁻¹ * G.chain (loop R) w (deformedGallery ν fun j => .C (y j)) j ∈ G.I (loop R) := by
  induction d with
  | zero => exact ⟨0, by simpa⟩
  | succ d ih =>
    obtain ⟨y, z, p⟩ := ih (by omega)
    obtain ⟨b, i, mi, e⟩ := G.exists_affineRootSL2_mul_iwahori _ w[d] (inv_mem (p d le_rfl)) (μ d)
    obtain ⟨b, rfl⟩ := mul_left_surjective (ν d) b
    have key (c) : (h * G.chain (loop R) w μ (d + 1))⁻¹ * (G.chain (loop R) w (deformedGallery ν fun j => .C (y j)) d * G.affineRootSL2 (loop R) w[d].aff (ν d * c)) =
        i⁻¹ * G.affineRootSL2 (loop R) w[d].aff (b⁻¹ * c) := by
      rw [G.chain_succ _ _ _ l, eq_inv_mul_of_mul_eq e.symm]; simp [mul_assoc]
    have same : GeneralLinearGroup.map (Loop.map π) (G.chain (loop R) w (deformedGallery ν fun j => .C (y j)) d) = .map (Loop.map π) (G.chain (loop R) w ν d) := by
      rw [(hom_loop π).chain, (hom_loop π).chain, gallery_map_bend]; congr 1; funext j; simp [deformedGallery, z]
    have low := near _ l
    rw [G.chain_succ _ _ ν l, map_mul, map_mul _ (G.chain ..), ← same, ← map_mul, ← map_mul, ← mul_one (ν d), key, map_mul,
      mul_mem_cancel_left (H := G.I _) ((Loop.maps π).mem_group G (inv_mem mi)), (hom_loop π).generalLinearGroup_map_affineRootSL2, affineRootSL2_mem_iwahori_iff, Loop.t_dvd] at low
    replace low : π (b 1 0).constantCoeff = 0 := by
      simpa [adjugate_fin_two, show ∀ s : R⟦X⟧, (s.map π).constantCoeff = π s.constantCoeff from fun _ => rfl] using low
    obtain ⟨v, ev⟩ := (unit (b 0 0).constantCoeff fun z => by simpa [z, low] using congr(π ($(SL2.det_eq b)).constantCoeff)).exists_right_inv
    let y' := Function.update y d (v * (b 1 0).constantCoeff)
    have old {j} (le : j ≤ d) : G.chain (loop R) w (deformedGallery ν fun j => .C (y' j)) j = G.chain (loop R) w (deformedGallery ν fun j => .C (y j)) j :=
      G.chain_congr _ fun i p => by simp [deformedGallery, y', (p.trans_le le).ne]
    refine ⟨y', fun j => by by_cases e : j = d <;> simp [y', e, z, low], fun j le => ?_⟩
    obtain le | rfl := Nat.of_le_succ le
    · rw [old le]; exact p j le
    rw [G.chain_succ _ _ (deformedGallery _ _) l, old le_rfl, deformedGallery, key]
    refine mul_mem (inv_mem mi) ((G.affineRootSL2_mem_iwahori_iff ..).2 (Loop.t_dvd.2 ?_))
    rw [SL2.mul_apply]; simp [adjugate_fin_two, y', ← mul_assoc, ev]

theorem eq_of_chain_bend_mem_I_loop {R : Type} [CommRing R] {ν : Gal R⟦X⟧} {y y' : ℕ → R} {h} (deep : ∀ μ, ∀ j ≤ w.length, (G.chain (loop R) w μ j)⁻¹ * h * G.chain (loop R) w μ j ∈ G.I (loop R))
    (m : ∀ j ≤ w.length, (G.chain (loop R) w (deformedGallery ν fun j => .C (y j)) j)⁻¹ * h * G.chain (loop R) w (deformedGallery ν fun j => .C (y' j)) j ∈ G.I (loop R)) :
    ∀ j < w.length, y j = y' j := fun j => j.strong_induction_on fun j ih l => by
  have := mul_mem (inv_mem (deep (deformedGallery ν fun j => .C (y j)) _ l)) (m _ l)
  simp only [G.chain_succ _ _ _ l] at this
  rw [G.chain_congr (μ := deformedGallery ν fun j => .C (y j)) (μ' := deformedGallery ν fun j => .C (y' j)) _ fun i p => ⟨rfl, by simp [deformedGallery, ih i p (p.trans l)]⟩] at this
  have : G.affineRootSL2 (loop R) w[j].aff ((SL2.lower (.C (y j)))⁻¹ * SL2.lower (.C (y' j))) ∈ G.I (loop R) := by simpa [deformedGallery, mul_assoc] using this
  rw [affineRootSL2_mem_iwahori_iff, Loop.t_dvd, SL2.mul_apply] at this
  simpa [adjugate_fin_two, neg_add_eq_zero] using this

theorem exists_close_chain_bend (G : Chevalley C n) (w) (μ : Gal (𝔊.Δ R)) : ∃ ν : Gal R⟦X⟧, ∀ (y : ℕ → R) j,
    Close G 𝔊 (G.stride * j) (G.chain (𝔊.disc R) w (deformedGallery μ fun j => Δ.teich 𝔊 (y j)) j) (G.chain (loop R) w (deformedGallery ν fun j => .C (y j)) j) := by
  suffices ∀ m : SL(2, 𝔊.Δ R), ∃ v : SL(2, R⟦X⟧), m.map Δ.trunc = v.map (Ideal.Quotient.mk _) by
    choose ν e using this
    refine ⟨ν ∘ μ, fun y => close_chain fun j a b => ?_⟩
    have : (deformedGallery μ (fun j => Δ.teich 𝔊 (y j)) j).map Δ.trunc = (deformedGallery (ν ∘ μ) (fun j => .C (y j)) j).map (Ideal.Quotient.mk _) := by
      rw [deformedGallery, map_mul, e]; simp [deformedGallery]
    exact congr($this a b)
  intro m
  let l (a b) : both R 𝔊 := ⟨(m a b, (m a b).series), (m a b).trunc_eq⟩
  obtain ⟨c, e⟩ := (isUnit_both (x := l 0 0 * l 1 1 - l 0 1 * l 1 0) (by
    rw [show (l 0 0 * l 1 1 - l 0 1 * l 1 0).1.1 = 1 from SL2.det_eq m]; simp)).exists_right_inv
  have one : c.1.1 = 1 := by simpa [l, SL2.det_eq] using congr(($e).1.1)
  have : Ideal.Quotient.mk (.span {(.X ^ 𝔊.r : R⟦X⟧)}) c.1.2 = 1 := Eq.trans (Eq.symm c.2) (by simp [one])
  replace e : ((m 0 0).series * (m 1 1).series - (m 0 1).series * (m 1 0).series) * c.1.2 = 1 := congr(($e).1.2)
  exact ⟨⟨!![(m 0 0).series, (m 0 1).series * c.1.2; (m 1 0).series, (m 1 1).series * c.1.2], by rw [det_fin_two_of]; linear_combination e⟩,
    by apply SL2.ext <;> simp [Δ.trunc_eq, this]⟩

@[simp] theorem gallery_bend_zero {A : Type} [CommRing A] (μ : Gal A) : deformedGallery μ (fun _ => 0) = μ := by funext j; simp [deformedGallery]

variable (G w) in
def Bends (h : GL n (𝔊.L R)) (μ ν : Gal (𝔊.Δ R)) (y : ℕ → R) : Prop :=
  ∀ j ≤ w.length, 𝔊.σ ((h * G.chain (𝔊.disc R) w μ j)⁻¹ * G.chain (𝔊.disc R) w (deformedGallery ν fun j => Δ.teich 𝔊 (y j)) j) ∈ G.I (𝔊.disc R)

theorem Setup.short (𝔖 : Setup G 𝔊 w) {j} (l : j ≤ w.length) : 100 * (G.stride * j) < G.stride * 𝔖.radius ∧ G.stride * 𝔖.radius < 𝔊.r :=
  ⟨by have := 𝔖.roomy; have := G.stride_pos; nlinarith, 𝔖.lt (by omega)⟩

theorem exists_bends (𝔖 : Setup G 𝔊 w) (π : R →ₐ[𝔊.k] 𝔊.k) (unit : ∀ c, π c ≠ 0 → IsUnit c) {μ ν : Gal (𝔊.Δ R)} {h} (m : h ∈ G.I (𝔊.disc R))
    (near : ∀ j ≤ w.length, 𝔊.map π ((h * G.chain (𝔊.disc R) w μ j)⁻¹ * G.chain (𝔊.disc R) w ν j) ∈ G.I (𝔊.disc 𝔊.k)) :
    ∃ y, (∀ j, π (y j) = 0) ∧ Bends G w h μ ν y := by
  obtain ⟨⟨μ', p⟩, ⟨ν', q⟩, h', r⟩ := And.intro (exists_close_chain_bend G w μ) (And.intro (exists_close_chain_bend G w ν) (exists_close m))
  have close (y j) := (r.mul (p (fun _ => 0) j)).inv.mul (q y j)
  simp only [map_zero, gallery_bend_zero] at close
  refine (exists_chain_bend_mem_I_loop (G := G) (w := w) (π : R →+* 𝔊.k) unit μ' ν' (r.mem_loop (NeZero.pos _) m) le_rfl fun j l => ?_).imp fun y k =>
    ⟨k.1, fun j l => ((close y j).σ_mem_iff (by have := 𝔖.short l; omega)).2 (k.2 j l)⟩
  have := (close (fun _ => 0) j).map π
  simp only [map_zero, gallery_bend_zero] at this
  exact this.mem_loop (by have := 𝔖.short l; omega) (near j l)

variable {T : Type} [CommRing T] [Algebra 𝔊.k T] (a : R →ₐ[𝔊.k] T)

theorem Bends.congr (𝔖 : Setup G 𝔊 w) {h μ ν y y'} {k : GL n (𝔊.Δ R)} (p : Bends G w (𝔊.incl k * h) μ ν y) (q : Bends G w h μ ν y')
    (m : 𝔊.incl k ∈ G.I (𝔊.disc R)) (one : GeneralLinearGroup.map (Δ.map a) k = 1) : ∀ j < w.length, a (y j) = a (y' j) := by
  obtain ⟨⟨ν', c⟩, k', r⟩ := And.intro (exists_close_chain_bend G w ν) (exists_close m)
  refine eq_of_chain_bend_mem_I_loop (G := G) (ν := ν'.map (PowerSeries.map a)) (h := .map (Loop.map a) k')
    (fun μ j l => conj_mem_I (G.within_chain ..) (G.chain_mem _ _ _ _) (G.map_mem_scheme _ r.scheme.2) fun b c => ?_) fun j l => ?_
  · have := (Loop.maps (a : R →+* T)).mem_pow ((r.entry b c ⟨(k b c, (k b c).series), Δ.trunc_eq _⟩ (k := 𝔊.r) (by simp)).1 (by simp [incl]))
    have low := (((loop T).map_mem_iff 𝔊.r (c := (Δ.map a (k b c)).series - (1 : Matrix n n _) b c)).2 ((Ideal.Quotient.eq_zero_iff_dvd (.X ^ 𝔊.r : T⟦X⟧) _).1 (by
      simp [← Δ.trunc_eq, show Δ.map a (k b c) = (1 : Matrix n n _) b c from congr($one b c), one_apply])))
    refine Disc.pow_anti _ (k := 𝔊.r) (by have := 𝔖.short l; omega) (Set.mem_of_eq_of_mem ?_ (add_mem this low))
    rw [map_sub, (hom_loop _).comm, map_sub, Δ.series_map]
    obtain rfl | e := eq_or_ne b c
    exacts [by simp, by simp [e]]
  · have := (Loop.maps (a : R →+* T)).mem_group G (((((c y j).inv.mul r).mul (c y' j)).σ_mem_iff (by have := 𝔖.short l; omega)).1
      (by simpa [mul_assoc] using mul_mem (inv_mem (p j l)) (q j l)))
    simpa only [map_mul, map_inv, (hom_loop _).chain, gallery_map_bend, PowerSeries.map_C] using! this

def Cong (c : ℕ) (g h : GL n (𝔊.L R)) : Prop := ∃ A B : Matrix n n (𝔊.Δ R),
  A.map (algebraMap _ _) = (𝔊.τ R).1 ^ c • g.1 ∧ B.map (algebraMap _ _) = (𝔊.τ R).1 ^ c • h.1 ∧ A.map (Δ.map a) = B.map (Δ.map a)

variable {a} {c c' : ℕ} {g h g' h' : GL n (𝔊.L R)}

theorem Cong.mul (p : Cong a c g h) (q : Cong a c' g' h') : Cong a (c + c') (g * g') (h * h') := by
  obtain ⟨⟨A, B, p⟩, A', B', q⟩ := And.intro p q
  exact ⟨A * A', B * B', by rw [Matrix.map_mul, p.1, q.1, smul_mul_smul_comm, pow_add, Units.val_mul],
    by rw [Matrix.map_mul, p.2.1, q.2.1, smul_mul_smul_comm, pow_add, Units.val_mul], by rw [Matrix.map_mul, Matrix.map_mul, p.2.2, q.2.2]⟩

theorem exists_numerator (b : (𝔊.disc R).Bounded c g) : ∃ A : Matrix n n (𝔊.Δ R), A.map (algebraMap _ _) = (𝔊.τ R).1 ^ c • g.1 := by
  choose A e using fun i j => (Disc.mem_pow _).1 (b i j)
  exact ⟨of A, Matrix.ext fun i j => by
    rw [Matrix.smul_apply, ← e, ← Units.val_pow_eq_pow_val, _root_.zpow_neg, zpow_natCast]; exact (Units.mul_inv_cancel_left ..).symm⟩

theorem cong_self (b : (𝔊.disc R).Within c g) : Cong a c g g := have ⟨A, e⟩ := exists_numerator b.1; ⟨A, A, e, e, rfl⟩

theorem cong_incl {k k' : GL n (𝔊.Δ R)} (e : GeneralLinearGroup.map (Δ.map a) k = .map (Δ.map a) k') : Cong a 0 (𝔊.incl k) (𝔊.incl k') :=
  ⟨k, k', by simp; rfl, by simp; rfl, congr(($e).1)⟩

theorem chain_bend_teich_congruent (ν : Gal (𝔊.Δ R)) {y y' : ℕ → R} (e : ∀ j < w.length, a (y j) = a (y' j)) : Cong a (G.stride * w.length)
    (G.chain (𝔊.disc R) w (deformedGallery ν fun j => Δ.teich 𝔊 (y j)) w.length) (G.chain (𝔊.disc R) w (deformedGallery ν fun j => Δ.teich 𝔊 (y' j)) w.length) := by
  obtain ⟨P, _, _, _, s, f, f', v, hf, hf', eq, hv⟩ : ∃ (P : Type) (_ : CommRing P) (_ : Algebra 𝔊.k P) (_ : IsReduced P) (s : R →ₐ[𝔊.k] P)
      (f f' : P →ₐ[𝔊.k] R) (v : ℕ → P), f.comp s = .id .. ∧ f'.comp s = .id .. ∧ a.comp f = a.comp f' ∧ ∀ j < w.length, f (v j) = y j ∧ f' (v j) = y' j := by
    let P := AlgHom.equalizer (a.comp (.fst 𝔊.k R R)) (a.comp (.snd 𝔊.k R R))
    exact ⟨P, _, _, isReduced_of_injective P.val Subtype.val_injective, (AlgHom.prod (.id _ R) (.id _ R)).codRestrict P fun _ => rfl,
      (AlgHom.fst ..).comp P.val, (AlgHom.snd ..).comp P.val, fun j => if l : j < w.length then ⟨(y j, y' j), e j l⟩ else 0, rfl, rfl,
      AlgHom.ext Subtype.prop, by simp +contextual⟩
  obtain ⟨A, h⟩ := exists_numerator (G.within_chain (𝔊.disc P) w (deformedGallery (ν.map (Δ.map s)) fun j => Δ.teich 𝔊 (v j)) w.length).1
  have key (f : P →ₐ[𝔊.k] R) (hf : f.comp s = .id ..) {y : ℕ → R} (e : ∀ j < w.length, f (v j) = y j) : (A.map (Δ.map f)).map (algebraMap _ _) =
      (𝔊.τ R).1 ^ (G.stride * w.length) • (G.chain (𝔊.disc R) w (deformedGallery ν fun j => Δ.teich 𝔊 (y j)) w.length).1 := by
    rw [G.chain_congr (w' := w) (μ' := (deformedGallery (ν.map (Δ.map s)) fun j => Δ.teich 𝔊 (v j)).map (Δ.map f)), ← map_chain]
    · ext i j; simpa [Ground.map] using congr(L.map f ($h i j))
    · exact fun j l => ⟨rfl, by rw [gallery_map_bend]; exact congrArg₂ (· * ·) (by ext; simp [hf]) (by simp [e j l])⟩
  exact ⟨_, _, key f hf fun j l => (hv j l).1, key f' hf' fun j l => (hv j l).2, by ext1; simp [eq]⟩

theorem Cong.σ (f : 2 ≤ 𝔊.F₀.f) (p : Cong a c g h) (l : c ≤ 𝔊.r) {k k' : GL n (𝔊.Δ R)} (e : 𝔊.incl k = 𝔊.σ g) (e' : 𝔊.incl k' = 𝔊.σ h)
    {T' : Type} [CommRing T'] [Algebra 𝔊.k T'] (b : R →ₐ[𝔊.k] T') (sq : ∀ x, a x = 0 → b x ^ 2 = 0) :
    GeneralLinearGroup.map (Δ.map b) k = .map (Δ.map b) k' := by
  obtain ⟨A, B, p, q, r⟩ := p
  obtain ⟨u, eu⟩ := (pow_dvd_pow _ l).trans 𝔊.ramified.associated.dvd
  ext i j : 2
  have : Δ.σ (algebraMap _ _ u * (A i j - B i j)) = RamanujanBound.Witt.ϖ (𝔊.ι R) • (k i j - k' i j) := (𝔊.disc R).injective (by
    have p := congr(L.σ ($p i j)); have q := congr(L.σ ($q i j))
    have e : algebraMap _ _ (k i j) = L.σ (g i j) := congr($e i j)
    have e' : algebraMap _ _ (k' i j) = L.σ (h i j) := congr($e' i j)
    simp at p q
    rw [Algebra.smul_def, RamanujanBound.Witt.ϖ, algebraMap_comm, eu]; simp [p, q, e, e']; ring)
  have zero : Δ.map a (algebraMap _ _ u * (A i j - B i j)) = 0 := by simp [show Δ.map a (A i j) = Δ.map a (B i j) from congr($r i j)]
  generalize algebraMap _ _ u * (A i j - B i j) = x at this zero
  refine sub_eq_zero.1 ((map_sub (Δ.map b) (k i j) (k' i j)).symm.trans ?_)
  generalize k i j - k' i j = y at this
  refine Δ.ext fun v => ?_
  have : y.digit v = x.digit (v.1, v.2 + 1) ^ 𝔊.p ^ (𝔊.F₀.f - 1) := sub_eq_zero.1 <| IsNilpotent.eq_zero ⟨𝔊.p ^ 1, by
    rw [← RamanujanBound.Witt.frob_apply (ι := 𝔊.ι R), map_sub, RamanujanBound.Witt.frob_apply, RamanujanBound.Witt.frob_apply, pow_one, ← pow_mul, pow_sub_one_mul 𝔊.F₀.f_pos.ne', ← 𝔊.F₀.q_eq,
      ← Δ.digit_σ, this]
    simp [Δ.digit]⟩
  rw [Δ.digit_map, Δ.digit_zero, this, map_pow]
  exact pow_eq_zero_of_le (Nat.one_lt_pow (by omega) 𝔊.F₀.p_prime.one_lt) (sq _ (by rw [← Δ.digit_map, zero, Δ.digit_zero]))

end ArthurParameters.Carrier
