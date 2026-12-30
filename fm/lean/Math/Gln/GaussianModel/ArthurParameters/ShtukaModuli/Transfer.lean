import Gln.GaussianModel.ArthurParameters.ShtukaModuli.ShtukaFamilies

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier
open Matrix Cartan Word Chevalley Ground
open scoped MatrixGroups LaurentSeries PowerSeries
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground}
  [CommRing R] [Algebra 𝔊.k R] [IsReduced R] [CommRing S] [Algebra 𝔊.k S] [IsReduced S] {w : List C.Node}

variable (𝔊) in
def frob {R : Type} [CommRing R] [Algebra 𝔊.k R] : R →+* R := RamanujanBound.Witt.frob (𝔊.ι R) 𝔊.F₀.f

@[simp] theorem frob_apply {R : Type} [CommRing R] [Algebra 𝔊.k R] (c : R) : frob 𝔊 c = c ^ 𝔊.q := by simp [frob, 𝔊.F₀.q_eq]

theorem q_pos : 0 < 𝔊.q := 𝔊.F₀.one_lt_q.pos

theorem pow_q_inj {a b : R} : a ^ 𝔊.q = b ^ 𝔊.q ↔ a = b :=
  ⟨fun e => sub_eq_zero.1 (IsNilpotent.eq_zero ⟨𝔊.q, by rw [← frob_apply, map_sub]; simp [e]⟩), congrArg _⟩

variable (𝔊 R) in
def both : Subring (𝔊.Δ R × R⟦X⟧) := (Δ.trunc.comp (.fst ..)).eqLocus ((Ideal.Quotient.mk _).comp (.snd ..))

theorem mem_both {x} : x ∈ both R 𝔊 ↔ ∀ i : Fin 𝔊.r, x.1.digit (i, 0) = x.2.coeff i := Δ.trunc_eq_iff _

theorem res_both (x : both R 𝔊) : x.1.1.res = x.1.2.constantCoeff := by simpa [Δ.res_eq] using mem_both.1 x.2 0

theorem isUnit_both {x : both R 𝔊} (u : IsUnit x.1.1.res) : IsUnit x :=
  (RingHom.isUnit_eqLocus_mk_iff _ _ x.2).2 (Prod.isUnit_iff.2 ⟨(Δ.isUnit_iff _).2 u, PowerSeries.isUnit_iff_constantCoeff.2 (res_both x ▸ u)⟩)

instance : Algebra (both R 𝔊) (𝔊.L R × R⸨X⸩) := (((algebraMap (𝔊.Δ R) (𝔊.L R)).prodMap (algebraMap R⟦X⟧ R⸨X⸩)).comp (both R 𝔊).subtype).toAlgebra

variable (𝔊 R) in
def double : Disc (both R 𝔊) (𝔊.L R × R⸨X⸩) where
  t := ⟨(𝔊.t R, .X), Δ.trunc_t⟩
  τ := MulEquiv.prodUnits.symm (𝔊.τ R, (loop R).τ)
  map_t := Prod.ext rfl (loop R).map_t
  injective := ((𝔊.disc R).injective.prodMap (loop R).injective).comp Subtype.val_injective
  isUnit c := isUnit_both (by simp)

theorem hom_fst : (double R 𝔊).Hom (𝔊.disc R) ((RingHom.fst ..).comp (both R 𝔊).subtype) (.fst ..) := ⟨rfl, fun _ => rfl⟩
theorem hom_snd : (double R 𝔊).Hom (loop R) ((RingHom.snd ..).comp (both R 𝔊).subtype) (.snd ..) := ⟨rfl, fun _ => rfl⟩

theorem hom_loop {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : (loop R).Hom (loop S) (PowerSeries.map f) (Loop.map f) :=
  ⟨PowerSeries.map_X f, fun c => by ext; simp [PowerSeries.coeff_coe, apply_ite f]⟩

theorem transfer_pow {x : 𝔊.L R × R⸨X⸩} {c : ℕ} {k : ℤ} (m : x ∈ (double R 𝔊).pow (-c)) (l : c + k ≤ 𝔊.r) :
    (x.1 ∈ (𝔊.disc R).pow k → x.2 ∈ (loop R).pow k) ∧ (x.2 ∈ (loop R).pow k → L.σ x.1 ∈ (𝔊.disc R).pow k) := by
  obtain low | high := le_total k (-c)
  · exact ⟨fun _ => Disc.pow_anti _ low (hom_snd.maps.mem_pow m), fun _ => Disc.pow_anti _ low ((𝔊.maps_σ R).mem_pow (hom_fst.maps.mem_pow m))⟩
  obtain ⟨j, rfl⟩ := Int.le.dest high
  replace l : j ≤ 𝔊.r := by omega
  obtain ⟨⟨⟨a, b⟩, e : a.trunc = Ideal.Quotient.mk _ b⟩, f⟩ := (Disc.mem_pow _).1 m
  have p : x.1 = ((𝔊.disc R).τ ^ (-c : ℤ)).1 * algebraMap _ _ a := f ▸ congrArg (· * _) (hom_fst.maps.zpow _)
  have q : x.2 = ((loop R).τ ^ (-c : ℤ)).1 * algebraMap _ _ b := f ▸ congrArg (· * _) (hom_snd.maps.zpow _)
  rw [p, q, map_mul, (𝔊.maps_σ R).zpow, L.σ_algebraMap]
  simp only [Disc.mul_map_mem]
  constructor
  · rintro ⟨a, rfl⟩
    refine (dvd_sub_left (dvd_mul_right _ a.series)).1 ((pow_dvd_pow _ l).trans ((Ideal.Quotient.eq_zero_iff_dvd (.X ^ 𝔊.r : R⟦X⟧) _).1 ?_))
    simp [← e, ← Δ.trunc_eq, loop]
  · rintro ⟨b, rfl⟩
    obtain ⟨v, h⟩ := Δ.trunc_surjective (𝔊 := 𝔊) (Ideal.Quotient.mk _ b)
    exact (dvd_sub_left (dvd_mul_right _ v.σ)).1 ((pow_dvd_pow _ l).trans (by simpa using Δ.dvd_σ (a - 𝔊.t R ^ j * v) (by simp [e, h, loop])))

theorem σ_injective : Function.Injective (L.σ : 𝔊.L R → _) :=
  (IsLocalization.injective_iff_map_algebraMap_eq (.powers (𝔊.t R)) _).2 fun _ _ => ⟨congrArg _, fun e => congrArg _ (Δ.ext fun i => (pow_q_inj (𝔊 := 𝔊)).1 (by
    rw [L.σ_algebraMap, L.σ_algebraMap] at e; rw [← Δ.digit_σ, (𝔊.disc R).injective e, Δ.digit_σ]))⟩

theorem mem_of_σ [PerfectRing R 𝔊.p] {φ h} {g : GL n (𝔊.L R)} (m : 𝔊.σ g ∈ G.group ((𝔊.disc R).gauge φ h)) : g ∈ G.group ((𝔊.disc R).gauge φ h) :=
  ⟨G.mem_scheme_of_map _ σ_injective m.1, fun a b => by
    obtain ⟨c, e⟩ := (Disc.mem_pow _).1 (m.2 a b)
    obtain ⟨c, rfl⟩ := Δ.σ_bijective.2 c
    refine (Disc.mem_pow _).2 ⟨c, σ_injective ?_⟩
    rw [map_mul, (𝔊.maps_σ R).zpow, L.σ_algebraMap, e]; simp [Ground.σ, one_apply]⟩

variable (G 𝔊) in
def Close (c : ℕ) (g : GL n (𝔊.L R)) (g' : GL n R⸨X⸩) : Prop :=
  ∃ γ ∈ G.scheme _, (double R 𝔊).Within c γ ∧ GeneralLinearGroup.map (.fst ..) γ = g ∧ GeneralLinearGroup.map (.snd ..) γ = g'

variable {c c' : ℕ} {g h : GL n (𝔊.L R)} {g' h' : GL n R⸨X⸩}

theorem close_of_mem {γ} (m : γ ∈ G.I (double R 𝔊)) : Close G 𝔊 0 (.map (.fst ..) γ) (.map (.snd ..) γ) := ⟨γ, m.1, within_of_mem m, rfl, rfl⟩

theorem close_one : Close G 𝔊 0 (1 : GL n (𝔊.L R)) 1 := by simpa using close_of_mem (one_mem (G.I (double R 𝔊)))

theorem _root_.ArthurParameters.Chevalley.HasTorus.entry {R Δ L : Type} [CommRing R] [CommRing Δ] [CommRing L] [Algebra Δ L] {D : Disc Δ L} {ρ : Δ →+* R} {g z}
    (p : G.HasTorus D ρ g z) (t : ρ D.t = 0) (a) : ∃ c, algebraMap Δ L c = g a a ∧ ρ c = char (G.wt a) z := by
  obtain ⟨u, m, y, rfl, e⟩ := p
  obtain rfl := funext e
  obtain ⟨c, f⟩ := (Disc.mem_pow _).1 (m.2 a a)
  simp at f
  exact ⟨(1 + D.t * c) * char (G.wt a) y, by simp [affTorus_eq, coe_torus, D.map_t, f, ← map_char], by simp [t, ← map_char]⟩

namespace Close
variable (p : Close G 𝔊 c g g')
include p

theorem mono (l : c ≤ c') : Close G 𝔊 c' g g' := p.imp fun _ p => ⟨p.1, p.2.1.mono l, p.2.2⟩

theorem inv : Close G 𝔊 c g⁻¹ g'⁻¹ := by obtain ⟨γ, m, b, rfl, rfl⟩ := p; exact ⟨_, inv_mem m, b.inv, by simp⟩

theorem mul (q : Close G 𝔊 c' h h') : Close G 𝔊 (c + c') (g * h) (g' * h') := by
  obtain ⟨⟨γ, m, b, rfl, rfl⟩, δ, m', b', rfl, rfl⟩ := And.intro p q; exact ⟨_, mul_mem m m', b.mul b', by simp⟩

theorem scheme : g ∈ G.scheme _ ∧ g' ∈ G.scheme _ := by obtain ⟨γ, m, -, rfl, rfl⟩ := p; constructor <;> exact G.map_mem_scheme _ m

theorem within : (𝔊.disc R).Within c g ∧ (loop R).Within c g' := by
  obtain ⟨γ, -, b, rfl, rfl⟩ := p
  exact ⟨b.imp (fun h i j => hom_fst.maps.mem_pow (h i j)) fun h i j => hom_fst.maps.mem_pow (h i j),
    b.imp (fun h i j => hom_snd.maps.mem_pow (h i j)) fun h i j => hom_snd.maps.mem_pow (h i j)⟩

theorem hom {f φ} (M : (𝔊.disc R).Hom (𝔊.disc S) f φ) (a : R →+* S) (e : ∀ x i, (f x).digit i = a (x.digit i)) :
    Close G 𝔊 c (.map φ g) (.map (Loop.map a) g') := by
  obtain ⟨γ, m, b, rfl, rfl⟩ := p
  have : (double R 𝔊).Hom (double S 𝔊) ((f.prodMap (PowerSeries.map a)).restrict _ _ fun x m => mem_both.2 fun i => by simp [e, mem_both.1 m i])
      (φ.prodMap (Loop.map a)) := ⟨Subtype.ext (Prod.ext M.map_t (hom_loop a).map_t), fun _ => Prod.ext (M.comm _) ((hom_loop a).comm _)⟩
  exact ⟨_, G.map_mem_scheme (φ.prodMap (Loop.map a)) m, b.imp (fun h i j => this.maps.mem_pow (h i j)) fun h i j => this.maps.mem_pow (h i j), rfl, rfl⟩

theorem map (a : R →ₐ[𝔊.k] S) : Close G 𝔊 c (𝔊.map a g) (.map (Loop.map a) g') := p.hom (Ground.hom a) a (Δ.digit_map a)

theorem σ : Close G 𝔊 c (𝔊.σ g) (.map (Loop.map (frob 𝔊)) g') := p.hom hom_σ _ (by simp)

theorem entry (a b) (x : both R 𝔊) {k : ℤ} (l : c + k ≤ 𝔊.r) :
    (g a b - algebraMap _ _ x.1.1 ∈ (𝔊.disc R).pow k → g' a b - algebraMap _ _ x.1.2 ∈ (loop R).pow k) ∧
      (g' a b - algebraMap _ _ x.1.2 ∈ (loop R).pow k → L.σ (g a b - algebraMap _ _ x.1.1) ∈ (𝔊.disc R).pow k) := by
  obtain ⟨γ, -, h, rfl, rfl⟩ := p
  exact transfer_pow (sub_mem (h.1 a b) (Disc.pow_anti _ (by omega) ((double R 𝔊).map_mem x))) l

theorem group {φ : (ι → ℤ) → ℤ} {hφ} (l : ∀ a b, c + φ (G.wt a - G.wt b) ≤ 𝔊.r) :
    (g ∈ G.group ((𝔊.disc R).gauge φ hφ) → g' ∈ G.group ((loop R).gauge φ hφ)) ∧
      (g' ∈ G.group ((loop R).gauge φ hφ) → 𝔊.σ g ∈ G.group ((𝔊.disc R).gauge φ hφ)) := by
  have this (a b) := p.entry a b (if a = b then 1 else 0) (l a b)
  refine ⟨fun m => ⟨p.scheme.2, fun a b => ?_⟩, fun m => ⟨G.map_mem_scheme _ p.scheme.1, fun a b => ?_⟩⟩ <;> have ⟨x, y⟩ := this a b <;>
    have z := m.2 a b <;> clear this <;> by_cases e : a = b <;> simp_all [Disc.gauge, Ground.σ]

theorem mem_loop (l : c < 𝔊.r) (m : g ∈ G.I (𝔊.disc R)) : g' ∈ G.I (loop R) := (p.group fun _ _ => by split <;> omega).1 m

theorem σ_mem_iff (l : c < 𝔊.r) : 𝔊.σ g ∈ G.I (𝔊.disc R) ↔ g' ∈ G.I (loop R) := by
  refine ⟨fun m => ⟨p.scheme.2, fun a b => Loop.mem_pow.2 fun j k => ?_⟩, (p.group fun _ _ => by split <;> omega).2⟩
  refine IsNilpotent.eq_zero ⟨𝔊.q, .trans ?_ (Loop.mem_pow.1 ((p.σ.mem_loop l m).2 a b) j k)⟩
  rw [← frob_apply, ← Loop.coeff_map]; congr 1; simp [one_apply]

theorem mem_iff [PerfectRing R 𝔊.p] (l : c < 𝔊.r) : g ∈ G.I (𝔊.disc R) ↔ g' ∈ G.I (loop R) := ⟨p.mem_loop l, fun m => mem_of_σ ((p.σ_mem_iff l).2 m)⟩

theorem torus_eq (l : c < 𝔊.r) {z z'} (x : G.HasTorus (𝔊.disc R) Δ.res g z) (y : G.HasTorus (loop R) PowerSeries.constantCoeff g' z') : z = z' := by
  refine G.torus_injective (Units.ext ?_)
  rw [coe_torus, coe_torus]; congr 1; ext a
  obtain ⟨⟨u, e, f⟩, v, e', f'⟩ := And.intro (x.entry Δ.res_t a) (y.entry PowerSeries.constantCoeff_X a)
  have := (p.entry a a ⟨(u, u.series), u.trunc_eq⟩ (k := (1 : ℕ)) (by omega)).1 (by simp [e])
  rw [← e', ← map_sub, Disc.map_mem_iff, pow_one, Loop.t_dvd, map_sub, sub_eq_zero, ← res_both] at this
  exact f.symm.trans (this.symm.trans f')

theorem hasTorus (l : c < 𝔊.r) {z} (y : G.HasTorus (loop R) PowerSeries.constantCoeff g' z) : G.HasTorus (𝔊.disc R) Δ.res (𝔊.σ g) (z ^ 𝔊.q) := by
  obtain ⟨z', x⟩ := exists_hasTorus Δ.res ((p.σ_mem_iff l).2 y.mem)
  obtain ⟨u, m, y, e, f⟩ := y
  refine p.σ.torus_eq (z' := z ^ 𝔊.q) l x ⟨_, (Loop.maps _).mem_group G m, _, by rw [e, map_mul, (hom_loop _).affTorus], fun i => ?_⟩ ▸ x
  rw [Pi.pow_apply, ← f]; exact Units.ext (frob_apply _)

end Close

theorem exists_preimage {Δ L Δ' L' : Type} [CommRing Δ] [CommRing L] [Algebra Δ L] [CommRing Δ'] [CommRing L'] [Algebra Δ' L'] {D : Disc Δ L}
    {D' : Disc Δ' L'} {f φ} (M : D.Hom D' f φ) (onto : Function.Surjective f) (unit : ∀ c, IsUnit (f c) → IsUnit c) :
    G.I D' ≤ (G.I D).map (GeneralLinearGroup.map φ) := fun g m => by
  have torus (z) : G.affTorus D' z ∈ (G.I D).map (GeneralLinearGroup.map φ) := by
    choose y e using fun i => onto (z i)
    exact ⟨_, G.affTorus_mem D fun i => (unit (y i) (by simp [e])).unit, (M.affTorus ..).trans (congrArg _ (by ext; simp [e]))⟩
  obtain ⟨u, p, z, rfl⟩ := (G.mem_I D').1 m
  refine mul_mem (G.gauge_le D' (by simp) (fun z _ => torus z) (fun α => onto.forall.2 fun c => ?_) p) (torus z)
  exact ⟨_, G.proUnipotentIwahori_le D (G.upper_mem D ⟨α, _⟩ le_rfl c), by rw [M.generalLinearGroup_map_affineRootSL2, SL2.map_upper]⟩

theorem exists_close (m : g ∈ G.I (𝔊.disc R)) : ∃ g', Close G 𝔊 0 g g' := by
  obtain ⟨γ, p, rfl⟩ := exists_preimage hom_fst (fun a => ⟨⟨(a, a.series), a.trunc_eq⟩, rfl⟩) (fun _ u => isUnit_both (u.map _)) m
  exact ⟨_, close_of_mem p⟩

theorem exists_close' (m : g' ∈ G.I (loop R)) : ∃ g ∈ G.I (𝔊.disc R), Close G 𝔊 0 g g' := by
  obtain ⟨γ, p, rfl⟩ := exists_preimage (hom_snd (𝔊 := 𝔊)) (fun b => have ⟨a, e⟩ := Δ.trunc_surjective (Ideal.Quotient.mk _ b); ⟨⟨(a, b), e⟩, rfl⟩)
    (fun x u => isUnit_both (res_both x ▸ u.map _)) m
  exact ⟨_, hom_fst.maps.mem_group G p, close_of_mem p⟩

theorem close_affineRootSL2 (s : C.Node) {μ : SL(2, 𝔊.Δ R)} {m : SL(2, R⟦X⟧)} (e : ∀ a b, (μ a b).trunc = Ideal.Quotient.mk _ (m a b)) :
    Close G 𝔊 G.stride (G.affineRootSL2 (𝔊.disc R) s.aff μ) (G.affineRootSL2 (loop R) s.aff m) :=
  ⟨G.affineRootSL2 (double R 𝔊) s.aff ⟨of fun a b => ⟨(μ a b, m a b), e a b⟩, (det_fin_two _).trans (Subtype.ext (Prod.ext (SL2.det_eq μ) (SL2.det_eq m)))⟩,
    G.affineRootSL2_mem_scheme _ _ _, G.within_affineRootSL2 .., hom_fst.generalLinearGroup_map_affineRootSL2 .., hom_snd.generalLinearGroup_map_affineRootSL2 ..⟩

theorem close_chain {μ : Gal (𝔊.Δ R)} {m : Gal R⟦X⟧} (e : ∀ j a b, (μ j a b).trunc = Ideal.Quotient.mk _ (m j a b)) (j) :
    Close G 𝔊 (G.stride * j) (G.chain (𝔊.disc R) w μ j) (G.chain (loop R) w m j) := by
  induction j with
  | zero => exact close_one
  | succ j ih =>
    refine ih.mul ?_
    unfold link; cases w[j]?
    exacts [close_one.mono (Nat.zero_le _), close_affineRootSL2 _ (e j)]

theorem isUnit_teich (m : SL(2, R)) : IsUnit (Δ.teich 𝔊 (m 0 0) * Δ.teich 𝔊 (m 1 1) - Δ.teich 𝔊 (m 0 1) * Δ.teich 𝔊 (m 1 0)) := by
  simp [Δ.isUnit_iff, SL2.det_eq]

variable (𝔊) in
def teich (m : Gal R) : Gal (𝔊.Δ R) := fun j =>
  ⟨of fun a b => Δ.teich 𝔊 (m j a b) * ![1, (isUnit_teich (𝔊 := 𝔊) (m j)).unit⁻¹.1] b, by
    rw [det_fin_two]; simp only [of_apply, cons_val_zero, cons_val_one]; linear_combination (isUnit_teich (𝔊 := 𝔊) (m j)).mul_val_inv⟩

theorem teich_hom (m : Gal R) (f : 𝔊.Δ R →+* 𝔊.Δ S) (a : R →+* S) (e : ∀ c, f (Δ.teich 𝔊 c) = Δ.teich 𝔊 (a c)) :
    (teich 𝔊 m).map f = teich 𝔊 (m.map a) := by
  funext j
  have : Units.map f.toMonoidHom (isUnit_teich (m j)).unit = (isUnit_teich (m.map a j)).unit := by ext; simp [e]
  apply SL2.ext <;> simp only [Gal.map_apply] <;> simp only [teich, ← this] <;> simp [e]

@[simp] theorem teich_map (m : Gal R) (a : R →ₐ[𝔊.k] S) : (teich 𝔊 m).map (Δ.map a) = teich 𝔊 (m.map a) := teich_hom _ _ _ (Δ.map_teich a)
@[simp] theorem teich_σ (m : Gal R) : (teich 𝔊 m).map Δ.σ = teich 𝔊 (m.map (frob 𝔊)) := teich_hom _ _ _ (by simp)

theorem trunc_teich (m : Gal R) (j a b) : (teich 𝔊 m j a b).trunc = Ideal.Quotient.mk _ (.C (m j a b)) := by
  have : Units.map Δ.trunc.toMonoidHom (isUnit_teich (𝔊 := 𝔊) (m j)).unit = 1 := by
    ext; simpa using congr(Ideal.Quotient.mk (.span {(.X ^ 𝔊.r : R⟦X⟧)}) (.C $(SL2.det_eq (m j))))
  have : Δ.trunc (isUnit_teich (𝔊 := 𝔊) (m j)).unit⁻¹.1 = 1 := congr(($this)⁻¹.1)
  fin_cases b <;> simp [teich, this]

@[simp] theorem res_teich (m : Gal R) (j a b) : (teich 𝔊 m j a b).res = m j a b := (res_both ⟨(teich 𝔊 m j a b, .C (m j a b)), trunc_teich m j a b⟩).trans (by simp)

theorem close_chamber (m : Gal R) (j) : Close G 𝔊 (G.stride * j) (G.chain (𝔊.disc R) w (teich 𝔊 m) j) (G.chamber w m j) :=
  G.chamber_eq_chain w m j ▸ close_chain (trunc_teich m) j

end ArthurParameters.Carrier
