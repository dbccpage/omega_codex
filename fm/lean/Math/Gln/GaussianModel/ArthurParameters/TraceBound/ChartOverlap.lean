import Gln.GaussianModel.ArthurParameters.TraceBound.Galleries
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Chart.Overlap
import Gln.GaussianModel.ArthurParameters.Trace.Limit.Valuation

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Bound
open Cartan Word Chevalley Ground RamanujanBound Chow Trace _root_.ArthurParameters.Carrier
open scoped MatrixGroups LaurentSeries
variable {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground} {w D : List C.Node}
  {R Λ : Type} [CommRing R] [Algebra 𝔊.k R] [CommRing Λ]
open Limit (along)

instance : Fact (ringChar 𝔊.k).Prime := ⟨ringChar.eq 𝔊.k 𝔊.p ▸ 𝔊.F₀.p_prime⟩

theorem jet_eq {X : Variety 𝔊.k} [X.Projective] [X.Integral] [IsDomain X.A] {T} (ψ : Cut.Natural X T) (v : T.Near R) (f : R →+* Λ) {x}
    (near : Limit.Around x fun a => f (v.eval a)) {j} {φ : Cut.Jet T.core j →+* Λ} (h : ∀ a, φ (Cut.Jet.of T.core j a) = f (v.eval a)) (a) :
    φ (Cut.Jet.tr T.core j (ψ.chart.hom a)) = f (ψ.val v a) := by
  obtain ⟨i, z⟩ := v.nilpotent
  obtain ⟨s, no, m, r⟩ := ψ.exists_rel a (j + i) x
  apply (near s no).mul_left_cancel
  dsimp only
  rw [← f.map_mul, r R v fun _ m => Cut.Cone.Near.kills_iff.1 z _ (Ideal.pow_le_pow_right (by omega) m), ← h, ← h, ← map_mul,
    show ψ.chart.hom a = ψ.hom a by rw [Cut.Chart.hom, Cut.Natural.chart]; exact ψ.mk_ring a]
  exact congrArg φ (r.frac.mono (by omega))

theorem exists_subalgebra (N : ℕ) (m : Bool → Gal R) {h} (minus : h ∈ G.NegativeUnipotentIwahori R) : ∃ B : Subalgebra 𝔊.k R, Algebra.FiniteType 𝔊.k B ∧
    (∃ p, along (B.val : B →+* R) p = h) ∧ ∀ i, ∃ l : Gal B, ∀ j < N, l.map (B.val : B →+* R) j = m i j := by
  let T := Set.range (fun p : Bool × Fin N × Fin 2 × Fin 2 => m p.1 p.2.1 p.2.2.1 p.2.2.2) ∪ ⋃ (a) (b), (h a b).coeff '' .Icc (h a b).order 0
  set B := Algebra.adjoin 𝔊.k T
  have mem (a b j) : (h a b).coeff j ∈ B := by
    by_cases z : (h a b).coeff j = 0
    · simp [z]
    refine Algebra.subset_adjoin (.inr (Set.mem_iUnion₂.2 ⟨a, b, j, ⟨HahnSeries.order_le_of_coeff_ne_zero z, not_lt.1 fun l => z ?_⟩, rfl⟩))
    have := minus.2 a b j (by split <;> omega)
    by_cases e : a = b <;> simpa [e, l.ne'] using this
  let A : Matrix n n (LaurentSeries B) := .of fun a b => ⟨fun j => ⟨_, mem a b j⟩, (h a b).isPWO_support.mono fun _ ne z => ne (Subtype.ext z)⟩
  have det : A.det = 1 := by
    ext j; exact congr(($(((Loop.map (B.val : B →+* R)).map_det A).trans ((G.det_eq_one minus.1).trans (map_one (Loop.map (B.val : B →+* R))).symm))).coeff j)
  exact ⟨B, .adjoin_of_finite (Set.toFinite T), ⟨A.nonsingInvUnit (det ▸ isUnit_one), Units.ext rfl⟩, fun i =>
    ⟨fun j => if l : j < N then ⟨.of fun a b => ⟨_, Algebra.subset_adjoin (.inl ⟨(i, ⟨j, l⟩, a, b), rfl⟩)⟩,
      (Matrix.det_fin_two _).trans (Subtype.ext (SL2.det_eq (m i j)))⟩ else 1, fun j l => by ext; simp [l]⟩⟩

structure Opposite (S S' : Side G 𝔊 w) (D : List C.Node) : Prop where
  word : S.word = D ++ D.reverse
  word' : S'.word = D.reverse ++ D
  len : S.F.len = D.length
  len' : S'.F.len = D.length
  cases : S.back.length = 0 ∧ S.F.q = 1 ∧ S'.back.length = D.length ∧ S'.F.q = 𝔊.q ∨ S.back.length = D.length ∧ S.F.q = 𝔊.q ∧ S'.back.length = 0 ∧ S'.F.q = 1

theorem opposite_sides {ξ} (h : G.Contracts ξ) (i) : Opposite (sides 𝔊 D h i) (sides 𝔊 D h !i) (half D i) := by
  cases i <;> constructor <;> simp [sides, half]

namespace Opposite
variable {S S' : Side G 𝔊 w} (o : Opposite S S' D) {g : GL n (LaurentSeries 𝔊.k)} (fix : along (frob 𝔊) g = g) {r} (reach : Limit.Same G (G.last D r) g)

include o in
theorem mul_q : S.F.q * S'.F.q = 𝔊.q := by obtain h | h := o.cases <;> simp [h]

abbrev pair : Limit.Pair 𝔊.k G S.word S'.word :=
  have fixed (F : Twist 𝔊.k) (h : F.q = 1 ∨ F.q = 𝔊.q) : along F.frob g = g := by
    obtain h | h := h
    exacts [by ext; simp [h], .trans (by ext; simp [h]) fix]
  ⟨D, _, rfl, o.word, o.word', S.F, S'.F, o.len, o.len', o.mul_q ▸ 𝔊.F₀.one_lt_q, g, fixed _ (by have := o.cases; omega), fixed _ (by have := o.cases; omega), r, reach⟩

theorem pair_σ : (o.pair fix reach).σ = frob (R := R) 𝔊 := by ext; simp [Limit.Pair.σ_apply, o.mul_q]

theorem same {s m : Gal R} {h} (p : (o.pair fix reach).Placed s m h) (j) (l : j ≤ w.length) :
    Limit.Same G (along (frob 𝔊) h * S.ch m ((along (frob 𝔊) h)⁻¹ * h) j) (along (algebraMap _ R) g * S'.ch s 1 j) := by
  have b := p.birkhoff.plus
  obtain ⟨core, -, back, out⟩ := p
  simp only [pair_σ, Limit.Pair.back, Limit.Pair.out, Limit.Pair.base, Limit.Pair.ℓ] at b back out core
  have := S.lengths; have := S'.lengths
  have : S.word.length = D.length + D.length := by simp [o.word]
  have one (F : Twist 𝔊.k) (e : F.q = 1) : along F.frob h = h := by ext; simp [e]
  obtain ⟨a, q, a', q'⟩ | ⟨a, q, a', q'⟩ := o.cases <;> obtain le | le := le_total j D.length
  · rw [S.rotated_chamber_eq_of_le_front_length (by omega), S'.rotated_chamber_eq_of_le_front_length (by omega)]
    simpa [a, a', S.F.gal_eq q, show S'.F.frob = frob (R := R) 𝔊 by ext; simp [q']] using back j le
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [S.rotated_chamber_eq_of_le_front_length (by omega), S'.rotation_chamber_back (by omega), show S'.front.length = D.length by omega]
    simpa [a, Limit.Same, mul_assoc] using mul_mem (out j (by omega)) core
  · rw [S.rotated_chamber_eq_of_le_front_length (by omega), S'.rotated_chamber_eq_of_le_front_length (by omega)]
    simpa [a, a', S'.F.gal_eq q'] using out j le
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [S.rotation_chamber_back (by omega), S'.rotated_chamber_eq_of_le_front_length (by omega), show S.front.length = D.length by omega]
  simpa [a', one _ q', Limit.Same, mul_assoc] using mul_mem (inv_mem b) (back j (by omega))

theorem exists_placed {s m : Gal R} {h} (p : (o.pair fix reach).Placed s m h) : ∃ (B : Subalgebra 𝔊.k R) (_ : Algebra.FiniteType 𝔊.k B) (s' m' h' : _),
    (o.pair fix reach).Placed s' m' h' ∧ along (B.val : B →+* R) h' = h ∧ (∀ a, S.coords m a = B.val (S.coords m' a)) ∧ ∀ a, S'.coords s a = B.val (S'.coords s' a) := by
  obtain ⟨B, fin, ⟨h, rfl⟩, all⟩ := exists_subalgebra (𝔊 := 𝔊) (D.length + D.length) (cond · s m) p.frame.minus
  obtain ⟨⟨s', es⟩, m', em⟩ := And.intro (all true) (all false)
  have l : S.word.length = D.length + D.length := by simp [o.word]
  have l' : S'.word.length = D.length + D.length := by simp [o.word']
  have ch {a : Gal B} {b} (e : ∀ j < D.length + D.length, a.map (B.val : B →+* R) j = b j) {u j} (l : j ≤ D.length + D.length) :
    along (B.val : B →+* R) (G.chamber u a j) = G.chamber u b j := (Limit.along_chamber ..).trans (G.chamber_congr fun i _ => ⟨rfl, e i (by omega)⟩)
  have gal {a : Gal B} {b} (e : ∀ j < D.length + D.length, a.map (B.val : B →+* R) j = b j) (F : Twist 𝔊.k) (j) (l : j < D.length + D.length) :
      (F.gal a).map (B.val : B →+* R) j = F.gal b j := by
    rw [F.map_gal]; exact congrArg (fun c : SL(2, R) => F.gal (fun _ => c) j) (e j l)
  have inj : Function.Injective (B.val : B →+* R) := Subtype.val_injective
  have out {j} (le : j ≤ D.length) : along (B.val : B →+* R) ((o.pair fix reach).out s' j) = (o.pair fix reach).out s j := by
    rw [Limit.Pair.out, map_mul, Limit.Pair.along_base, ch es (by omega)]; rfl
  refine ⟨B, fin, s', m', h, ⟨?_, ⟨Limit.minus_of_along inj p.frame.minus, Limit.Same.of_map inj (out le_rfl ▸ p.frame.plus)⟩,
    fun j (le : j ≤ D.length) => .of_map inj ?_, fun j (le : j ≤ D.length) => .of_map inj ?_⟩, rfl,
    fun a => ((map_value ..).trans (S.F.model.le a.2 R _ _ (.of_eq (l ▸ em)))).symm, fun a => ((map_value ..).trans (S'.F.model.le a.2 R _ _ (.of_eq (l' ▸ es)))).symm⟩
  · simpa [Limit.Same] using Limit.Same.of_map (G := G) (g := 1) (h := G.last S'.word (S'.F.gal s')) inj (by rw [ch (gal es _) l'.le]; simpa [Limit.Same] using p.core)
  · rw [Limit.Pair.back, map_mul, map_mul, Limit.Pair.along_base, Limit.along_frob, ch em (by omega), ch (gal es _) (Nat.add_le_add_left le _)]
    exact p.back j le
  rw [out le, map_mul, ch (gal em _) (Nat.add_le_add_left le _), Limit.Pair.σ, ← Limit.along_along, Limit.along_frob, Limit.along_frob]
  exact p.out j le

theorem birkhoff {s m : Gal R} {h} (p : (o.pair fix reach).Placed s m h) : G.Birkhoff (G.last S.word (S.F.gal m)) ((along (frob 𝔊) h)⁻¹ * h) := by
  simpa only [pair_σ] using p.birkhoff

theorem last_mem [Algebra 𝔊.k Λ] {s m : Gal R} {h} (p : (o.pair fix reach).Placed s m h) {π : R →+* Λ} (one : along π h = 1) :
    along π (G.last S.word (S.F.gal m)) ∈ G.I (loop Λ) := by
  have e : along π ((along (frob 𝔊) h)⁻¹ * h) = 1 := by
    rw [map_mul, map_inv, Limit.along_along, show π.comp (frob 𝔊) = (frob 𝔊).comp π by ext; simp, ← Limit.along_along π, one]; simp
  simpa only [Limit.Same, e, inv_one, one_mul] using
    Limit.Same.map (G := G) (g := (along (frob 𝔊) h)⁻¹ * h) (h := G.last S.word (S.F.gal m)) (o.birkhoff fix reach p).plus π

variable {𝔖 : Setup G 𝔊 w} [𝔖.Wide] {E : Embedding 𝔖} (M : E.Moduli) (t t' : M.X.G →+ ℤ) {γ γ' : G.points 𝔊.F.K} {δ : 𝔖.Γ}
  (close : Close G 𝔊 (G.stride * w.length) (𝔊.const _ (γ.1⁻¹ * δ.1 * γ'.1)) g) {N : ℕ} (le : N ≤ 𝔊.p ^ (𝔊.F₀.f - 1))
include close

theorem meets {s : Gal 𝔊.k} (core : G.last S'.word (S'.F.gal s) ∈ G.I (loop _)) (mem : (M.chart S' γ' t').pt (S'.F.model.coords s).pt ∈ (M.chart S γ t).core) :
    Limit.Same G 1 ((o.pair fix reach).back s 0) := by
  obtain ⟨m, z, p, l⟩ := M.exists_lies mem
  have e := M.chart_pt t' ((S'.point core).lies 𝔖 γ')
  have := S.lengths; have := S'.lengths; have := o.cases
  have : S.word.length = D.length + D.length := by simp [o.word]
  have h := mul_mem p.core ((M.chart_pt_eq t t' close p.core core).1
    ((M.chart_pt t p).trans (((Variety.Coords.isMax_pt _).eq_of_ge (e.ge.trans l)).trans e.symm)) S.front.length (by omega))
  rw [S.rotated_chamber_eq_of_le_front_length le_rfl, ← S.lengths.2.1, mul_inv_cancel_left] at h
  obtain ⟨a, q, a', q'⟩ | ⟨a, q, a', q'⟩ := o.cases
  case inr => simpa [Limit.Same, Limit.Pair.back, Limit.Pair.base, Side.ch, a', show S.front.length = D.length by omega, show D.length ≤ S'.front.length by omega] using! h
  rw [S'.rotation_chamber_back (by omega), show S.front.length - S'.front.length = D.length by omega] at h
  have := (Loop.maps S'.F.frob).mem_group G (mul_mem h (inv_mem core))
  rw [Limit.Same, Limit.Pair.back, add_zero, Limit.chamber_gal _ _ (o.pair fix reach).len'.ge, ← Limit.Pair.frob_base', ← map_mul]
  simpa only [inv_one, one_mul, mul_assoc, mul_inv_cancel, mul_one] using! this

include le

theorem exists_scale {T : Type} [CommRing T] [Algebra 𝔊.k T] [Algebra.FiniteType 𝔊.k T] [IsReduced R] [Algebra.FiniteType 𝔊.k R] {s m : Gal R} {h}
    (p : (o.pair fix reach).Placed s m h) (a : R →ₐ[𝔊.k] T) {I : Ideal T} (nil : ∀ x ∈ I, x ^ N = 0) (near : ∀ i j l, a (((h.1 - 1) i j).coeff l) ∈ I) :
    ∃ (v : S.F.cone.Near T) (v' : S'.F.cone.Near R) (χ : _), v.eval = a.comp (S.coords m) ∧ v'.eval = S'.coords s ∧
      a.comp ((M.twisted S' γ' t').val v') = Variety.scale ((M.twisted S γ t).val v) χ := by
  let π := (Ideal.Quotient.mk I).comp (a : R →+* T)
  have one : along π h = 1 := by
    ext i j l
    have : π (((h.1 - 1) i j).coeff l) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (near i j l)
    simpa [sub_eq_zero, Limit.coeff_one] using this
  have b := o.birkhoff fix reach p
  have last : G.last S'.word (S'.F.gal s) ∈ G.I (loop R) := p.core
  have core : S.F.cone.core ≤ I.comap (S.coords (m.map a)) := S.core_iff.2 <| by
    have := o.last_mem fix reach p one
    rwa [← Limit.along_along, Limit.along_chamber, S.F.map_gal, along] at this
  obtain ⟨v, hv⟩ : ∃ v : S.F.cone.Near T, v.eval = a.comp (S.coords m) := by
    have (f) (mem : f ∈ S.F.cone.core) : IsNilpotent (S.coords (m.map (a : R →+* T)) f) := ⟨N, nil _ (Ideal.mem_comap.1 (core mem))⟩
    exact ⟨S.near _ this, by rw [Side.near_eval, S.comp_coords]⟩
  have zero : S'.F.cone.core ≤ Ideal.comap (S'.coords s) ⊥ := S'.core_iff.2 ((Loop.maps _).mem_group G last)
  obtain ⟨v', hv'⟩ : ∃ v : S'.F.cone.Near R, v.eval = S'.coords s := by
    have (f) (mem : f ∈ S'.F.cone.core) : IsNilpotent (S'.coords s f) := by rw [Ideal.mem_bot.1 (Ideal.mem_comap.1 (zero mem))]; exact .zero
    exact ⟨S'.near _ this, by rw [Side.near_eval]⟩
  obtain ⟨χ, eq⟩ := M.val_overlap t t' close (S := S) (S' := S') (m := m) (s := s) (a := a)
    ⟨(along (frob 𝔊) h)⁻¹ * h, h, b, last, p.frame.minus, by rw [along, mul_inv_cancel_left], by simpa only [Limit.Same, along] using o.same fix reach p, I,
      fun x m => pow_eq_zero_of_le le (nil x m), by rwa [along] at one⟩ v (v'.andThen a) hv (congrArg a.comp hv')
  exact ⟨v, v', χ, hv, hv', ((M.twisted S' γ' t').map a v' (v'.andThen a) rfl).symm.trans eq⟩

theorem overlap : (o.pair fix reach).Overlap (M.chart S γ t) (M.chart S' γ' t') N := by
  refine ⟨o.meets fix reach M t t' close, fun {R} _ _ _ _ {s m h ρ e} placed near ⟨_, φ, hφ, mat⟩ => ?_⟩
  obtain ⟨B, fin, s', m', h, p, rfl, em, es⟩ := o.exists_placed fix reach placed
  obtain ⟨T, _, _, _, a, f, inj, comm⟩ : ∃ (T : Type) (_ : CommRing T) (_ : Algebra 𝔊.k T) (_ : Algebra.FiniteType 𝔊.k T) (a : B →ₐ[𝔊.k] T)
      (f : T →+* R ⧸ Ideal.span {ρ ^ N}), Function.Injective f ∧ ∀ b, f (a b) = Ideal.Quotient.mk _ (B.val b) :=
    ⟨_, _, _, inferInstance, Ideal.Quotient.mkₐ _ (RingHom.ker ((Ideal.Quotient.mk (.span {ρ ^ N})).comp (B.val : B →+* R))), _, RingHom.kerLift_injective _, fun _ => rfl⟩
  obtain ⟨v, v', χ, hv, hv', eq⟩ := o.exists_scale fix reach M t t' close le p a (I := (Ideal.span {Ideal.Quotient.mk _ ρ}).comap f)
    (fun x m => (map_eq_zero_iff f inj).1 <| by simpa [← (Ideal.Quotient.mk _).map_pow, -map_pow, f.map_pow] using pow_dvd_pow_of_dvd (Ideal.mem_span_singleton.1 m) N)
    fun i j l => Ideal.mem_span_singleton.2 <| comm _ ▸ map_dvd _ (by simpa [Limit.coeff_one, apply_ite Subtype.val] using near i j l)
  have ev (c) : f (v.eval c) = Ideal.Quotient.mk _ (S.coords m c) := by rw [em, ← comm, hv, AlgHom.comp_apply]
  rw [← hv'] at es
  obtain ⟨x, ax⟩ := Limit.exists_around (Limit.relevant_evalAt S.F.model m)
  obtain ⟨x', ax'⟩ := Limit.exists_around (Limit.relevant_evalAt S'.F.model s)
  have around : Limit.Around (X := S.F.cone.B) x fun c => f (v.eval c) := fun s no => (congrArg IsUnit (ev _)).mpr (((ax s).1 no).map _)
  obtain ⟨j, z⟩ := v.nilpotent
  obtain ⟨ψ, hψ⟩ := Cut.Jet.exists_eval (f.comp v.eval.toRingHom) x around fun c m => (congrArg f (Cut.Cone.Near.kills_iff.1 z c m)).trans f.map_zero
  refine ⟨j, ψ, fun c => (hψ c).trans (ev c), fun d => ?_⟩
  obtain ⟨c, u, mat⟩ := mat d
  refine ⟨_, (u.map (Ideal.Quotient.mk _)).mul ((χ.val_isUnit d).map f), fun y m => ?_⟩
  have e₁ := jet_eq (M.twisted S' γ' t') v' (B.val : B →+* R) (x := x') (fun s no => (congrArg IsUnit (es _)).mp ((ax' s).1 no)) (fun a => (hφ a).trans (es a)) y
  have e₂ := congr(f ($eq y))
  rw [AlgHom.comp_apply, comm, Variety.scale_apply _ _ m, map_mul, ← jet_eq (M.twisted S γ t) v f around hψ y] at e₂
  rw [Function.comp_apply, mat y m, map_mul, mul_assoc]
  exact congrArg _ ((congrArg _ e₁).trans e₂)

end Opposite
end ArthurParameters.Bound
