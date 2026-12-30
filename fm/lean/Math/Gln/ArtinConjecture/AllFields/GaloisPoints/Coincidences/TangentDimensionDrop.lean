import Gln.ArtinConjecture.AllFields.GaloisPoints.Coincidences.LocalCupProducts
import Gln.ArtinConjecture.AllFields.GaloisPoints.Coincidences.SpecialFibre
import Gln.ArtinConjecture.AllFields.GaloisPoints.ArrowsWithCharts
import Gln.ArtinConjecture.AllFields.GaloisPoints.MovingCoincidences
noncomputable section
namespace ArtinAllFields.Gal.GaloisCoincidences
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S T : F.Lev} {J : Finset F.Prime} {v : F.Prime}
  {i l : Fin (n + 1)} {z : Point (Y n b S)}

variable (F n) in
structure Lin : Type 1 where
  u : ∀ {R : Type} [CommRing R], GPt F n R → F.Prime → F.G → R
  map : ∀ {R R' : Type} [CommRing R] [CommRing R'] (P : GPt F n R) (f : R →+* R') (v g), u (P.map f) v g = f (u P v g)

variable (F i l) in
def std : Lin F n := ⟨fun P _ g => P.ratio i l g - 1, by simp [ratio_map]⟩

def rk (L : Lin F n) (i l : Fin (n + 1)) (z : Point (Y n b S)) : ℕ := finrank z.k (z.arrowsWith i l (L.u z.pt))

def Steady (L : Lin F n) (z : Point (Y n b S)) : Prop :=
  ∀ J, ∀ d ∈ (upt n b S).fib z.f J, ∀ v, Wild v → ∃ c, ∀ g ∈ Dec v, d.1 (L.u (upt n b S) v g) = L.u z.pt v g * c

theorem d_sub {R R' : Type} [CommRing R] [CommRing R'] {f : R →+* R'} {s d} (hd : d ∈ Der f s) (a c) : d (a - c) = d a - d c :=
  (AddMonoidHom.mk' d hd.1).map_sub a c

theorem steady_std (h0 : I0 n b S ≤ z.ker) : Steady (std F i l) z := fun _ _ hd _ w =>
  ⟨0, fun g hg => by simp [std, d_sub hd.1, d_one hd.1, fib_ratio h0 hd (.inl w) hg]⟩

theorem arrows_eq (L : Lin F n) : z.arrowsWith i l (L.u z.pt) =
    arrowsOf S ((upt n b S).ratio i l) ((upt n b S).slope b i l) (decide (l < i)) (L.u (upt n b S)) z.f := by
  unfold Point.arrowsWith arrowsOf
  congr 1
  exacts [funext (ratio_map _ _ i l), funext (slope_map _ _ i l), funext₂ (L.map _ _)]

theorem ratio_one_mem : (upt n b S).ratio i l 1 - 1 ∈ I0 n b S := Ideal.Quotient.eq.1 (by rw [← ratio_map, specialFibreEquations_map_mk.ratio_one, map_one])
theorem ratio_mul_mem (g h) : (upt n b S).ratio i l (g * h) - (upt n b S).ratio i l g * (upt n b S).ratio i l h ∈ I0 n b S :=
  Ideal.Quotient.eq.1 (by simp only [map_mul, ← ratio_map, specialFibreEquations_map_mk.ratio_mul])

theorem ratio_unr_mem (g) (h : g ∈ inertiaOff F.G S.set) : (upt n b S).ratio i l g - 1 ∈ I0 n b S := by simp [ratio_unr h]

theorem finite (h0 : I0 n b S ≤ z.ker) (L : Lin F n) (i l) : FiniteDimensional z.k (z.arrowsWith i l (L.u z.pt)) := by
  rw [arrows_eq]; exact finite_arrowsOf p_mem_I0 ratio_one_mem ratio_mul_mem (cont_ratio i l) ratio_unr_mem _ _ _ h0
theorem openOn_rk (L : Lin F n) (i l) (r : ℕ) : OpenOn (I0 n b S) fun z => rk L i l z ≤ r :=
  (openOn_arrowsOf p_mem_I0 ratio_one_mem ratio_mul_mem (cont_ratio i l) ratio_unr_mem ((upt n b S).slope b i l) (decide (l < i))
    (L.u (upt n b S)) r).imp fun _ H z h => by dsimp only; rw [rk, arrows_eq]; exact H z h
theorem rk_at (h0 : I0 n b S ≤ z.ker) (h : S ≤ T) (d : T.IsDeep) (L : Lin F n) (i l) : rk L i l (z.at h) = rk L i l z := by
  rw [rk, arrowsWith_at h0 h d]
  exact congrArg (fun P : GPt F n z.k => finrank z.k (z.arrowsWith i l (L.u P))) (z.pt_at h)

theorem exists_opp (h0 : I0 n b S ≤ z.ker) (i l) : ∃ ρ, Opp S (Y n b S) ρ (z.pt.ratio i l) (z.pt.ratio l i) :=
  (exists_ratioRep h0 i l).imp fun _ H => ⟨by simpa using h0 p_mem_I0, H.1, H.2, by simp [H.2, GPt.ratio, mul_comm]⟩

theorem isLoc {u β} (h : β ∈ z.arrowsWith i l u) : IsLoc v (Y n b S) (z.pt.ratio i l) β.1 := ⟨h.2.1, fun g _ => h.1 g⟩

theorem localProduct_eq_zero_of_slope (hS : S.IsDeep) (h0 : I0 n b S ≤ z.ker) (ne : i ≠ l) {β γ} (hγ : γ ∈ z.arrows l i) (hv : v ∈ S.primes)
    (off : ¬ (Wild v ∧ up v = decide (l < i))) (hβ : IsLoc v (Y n b S) (z.pt.ratio i l) β)
    (sl : Deep v → β (tau v) = z.pt.slope b i l v * β (frob v)) : pr v (Y n b S) β γ.1 = 0 := by
  obtain ⟨ρ, o⟩ := exists_opp h0 i l
  obtain w | d : Wild v ∨ Deep v := hS _ (S.mem_primes.1 hv)
  · rw [o.symm.flip (isLoc hγ) hβ, o.symm.localProduct_eq_zero_of_coboundary hβ (hγ.2.2.2.2.1 v ⟨w, ?_⟩), neg_zero]
    revert off; cases up v <;> simp [w] <;> omega
  · refine o.pr_eq_zero_of_tau_eq_mul_frob d hβ (isLoc hγ) (sl d) (hγ.2.2.2.1 v d) fun e => ?_
    have c := collides_of_frob h0 d ((specialFibreEquations_pt h0).ratio_eq.1 e)
    exact ⟨by simp only [GPt.slope, GPt.ratio, c _ (frob_mem v), c _ (pow_mem (frob_mem v) _), c _ (inv_mem (frob_mem v)),
      c _ (inv_mem (tau_mem d.not_wild))], fun g hg => (specialFibreEquations_pt h0).ratio_eq.2 (c g hg)⟩

variable (b J i l) in
structure IsDer {k : Type} [Field k] (P : GPt F n k) (L : Lin F n) (Q : Set F.Prime) (ξ β β' : F.G → k) : Prop where
  mul : ∀ g h, β' (g * h) = β' g + P.ratio i l g * (β' h + ξ g * β h)
  unr : ∀ g ∈ inertiaOff F.G (F.prime ⁻¹' Q), β' g = 0 ∧ ξ g = 0
  old : ∀ v ∈ J, ∀ g ∈ Dec v, ξ g = 0
  deep : ∀ v ∈ J, Deep v → β' (tau v) = P.slope b i l v * β' (frob v)
  wild : ∀ v, Wild v ∧ up v = decide (l < i) → ∃ c, ∀ g ∈ Dec v, β' g = L.u P v g * c

open TrivSqZeroExt in
theorem exists_der (hS : S.IsDeep) {y : Point (Y n b S)} (y0 : I0 n b S ≤ y.ker) (le : y.ker ≤ z.ker) {P} (eP : z.pt = P) {L}
    (st : Steady L z) (e : rk L i l y = rk L i l z) {d} (hd : d ∈ (upt n b S).fib z.f J) (hy : d.1 ∈ Der z.f y.ker) (Q : Set F.Prime)
    (hQ : ∀ w ∉ Q, ¬ Wild w ∧ P.η w = 0 ∧ ∀ j, d.1 ((upt n b S).η w j) = 0)
    (hu : ∀ g ∈ inertiaOff F.G (F.prime ⁻¹' Q), P.ratio i l g = 1) {β} (hβ : β ∈ z.arrowsWith i l (L.u P)) :
    ∃ β', IsCont (Y n b S) β' ∧ IsDer b J i l P L Q (fun g => d.1 ((upt n b S).ratio i l g) / P.ratio i l g) β.1 β' := by
  subst eP
  have h0 := y0.trans le
  have ne := (specialFibreEquations_pt h0).ratio_ne i l
  have Z := specialFibreEquations_map_dual h0 hd
  have fr (g) : z.f ((upt n b S).ratio i l g) = z.pt.ratio i l g := (ratio_map ..).symm
  rw [arrows_eq] at hβ
  rw [rk, rk, arrows_eq, arrows_eq] at e
  obtain ⟨B, ⟨b1, b2, b3, b4, b5, -⟩, e1, -⟩ :=
    arrowsOf_deform p_mem_I0 ratio_one_mem ratio_mul_mem (cont_ratio i l) ratio_unr_mem _ _ _ y0 le e hy hβ
  have new (w) (m : w ∈ S.primes) (q : w ∉ Q) : Deep w ∧ ((upt n b S).map (dual hd.1)).η w = 0 :=
    ⟨(hS _ (S.mem_primes.1 m)).resolve_left (hQ w q).1, by
      ext j; exacts [(fst_dual hd.1 _).trans (congrFun (hQ w q).2.1 j), (snd_dual hd.1 _).trans ((hQ w q).2.2 j)]⟩
  set ξ := fun g => d.1 ((upt n b S).ratio i l g) / z.pt.ratio i l g
  have ξm (g h) : ξ (g * h) = ξ g + ξ h := by
    have := congrArg snd (Z.ratio_mul i l g h)
    simp only [ratio_map, DualNumber.snd_mul, fst_dual, snd_dual, fr] at this
    simp only [ξ, this, (specialFibreEquations_pt h0).ratio_mul]
    field_simp [ne g, ne h]; ring
  have ξc : IsCont (Y n b S) ξ := ((isCont_der (p := p) (R := z.k) ⟨1, by simpa using h0 p_mem_I0⟩ hy (cont_ratio i l)).mul
    (((cont_ratio i l).algebraMap z.k).comp continuous_inv)).congr fun g => (eq_div_iff (ne g)).2 (by
      rw [show algebraMap _ z.k = z.f from rfl, fr, mul_assoc, ← (specialFibreEquations_pt h0).ratio_mul, inv_mul_cancel, (specialFibreEquations_pt h0).ratio_one, mul_one])
  have ξu := unr_of_tau (T := S) (Q := Q) (ℓ := 1) ξc (by simp) (fun g h => by simp [ξ, ratio_unr h, d_one hy])
    (fun g _ h => by simp [ξm]) fun w m q => ⟨(new w m q).1, by
      have t := Z.tau w (new w m q).1 (new w m q).2
      exact div_eq_zero_iff.2 (.inl (by simpa [ratio_map] using congrArg snd (Z.ratio_eq.2 ((t i).trans (t l).symm))))⟩
  have mul (g h) : (B.1 (g * h)).snd = (B.1 g).snd + z.pt.ratio i l g * ((B.1 h).snd + ξ g * β.1 h) := by
    simp [b1, ← e1, fr, ξ]; field_simp [ne g]
  have c : IsCont (Y n b S) fun g => (B.1 g).snd := b2.map ((sndHom z.k z.k).restrictScalars _)
  refine ⟨_, c, mul, fun g hg => ⟨?_, ξu g hg⟩, fun v m g hg => by simp [ξ, fib_ratio h0 hd (.inr m) hg],
    fun v m dp => by simp [b4 v dp, fib_slope h0 hd m dp, Point.pt, slope_map], fun v w => ?_⟩
  · refine unr_of_tau (T := S) c ne (fun g h => by simp [b3 g h]) (fun g hg h => ?_) (fun w m q => ⟨(new w m q).1, ?_⟩) g hg
    · have : β.1 g = 0 := unr_of_tau hβ.2.1 ne hβ.2.2.1 (fun g hg h => by simp [hβ.1, fr, hu g hg])
        (fun w m q => ⟨(new w m q).1, (hβ.2.2.2.1 w (new w m q).1).trans
          (mul_eq_zero_of_left ((slope_map ..).symm.trans (slope_zero (hQ w q).2.1)) _)⟩) g hg
      simp [mul, this, ξu g hg, hu g hg]
    · exact congrArg snd ((b4 w (new w m q).1).trans
        (mul_eq_zero_of_left ((slope_map _ (dual hd.1) ..).symm.trans (slope_zero (new w m q).2)) _))
  · obtain ⟨c, H⟩ := st J d hd v w.1
    exact ⟨(B.2 v).snd + c * (B.2 v).fst, fun g hg => by simp [b5 v w g hg, H g hg, Point.pt, L.map]; ring⟩

theorem cont_down (h : S ≤ T) {f : F.G → z.k} (c : IsCont (Y n b T) (X := (z.at h).k) f) : IsCont (Y n b S) f :=
  let _ := (lower n b h).toAlgebra
  let _ : Algebra (Y n b T) z.k := (z.f.comp (lower n b h)).toAlgebra
  have : IsScalarTower (Y n b T) (Y n b S) z.k := .of_algebraMap_eq fun _ => rfl
  have c : IsCont (Y n b T) (X := z.k) f := c
  c.extend (IsCont.jacobson_le (lower n b h))

theorem add_le {k U V : Type} [Field k] [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] {A B : Submodule k V}
    (_ : FiniteDimensional k B) (le : A ≤ B) (f : U →ₗ[k] V) (hB : ∀ a, f a ∈ B) (hA : ∀ a, f a ∈ A → a = 0) :
    finrank k A + finrank k U ≤ finrank k B := by
  have r : LinearMap.range f ≤ B := by rintro _ ⟨a, rfl⟩; exact hB a
  have := Submodule.finiteDimensional_of_le le
  have := Submodule.finiteDimensional_of_le r
  have : A ⊓ LinearMap.range f = ⊥ := eq_bot_iff.2 (by rintro _ ⟨m, a, rfl⟩; simp [hA a m])
  rw [← LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero f).2 fun a h => hA a (by simp [h])),
    ← Submodule.finrank_sup_add_finrank_inf_eq, this, finrank_bot]
  exact Submodule.finrank_mono (sup_le le r)

structure IsMate (L : Lin F n) (i l : Fin (n + 1)) (z : Point (Y n b S)) (γ : (F.G → z.k) × (F.Prime → z.k)) : Prop where
  mem : γ ∈ z.arrows l i
  new : γ.1 ∉ z.own l i
  orth : ∀ v c, pr v (Y n b S) (fun g => L.u z.pt v g * c) γ.1 = 0

theorem isMate_std (h0 : I0 n b S ≤ z.ker) {γ} (h : γ ∈ z.arrows l i) (new : γ.1 ∉ z.own l i) : IsMate (std F i l) i l z γ :=
  ⟨h, new, fun _ _ => let ⟨_, o⟩ := exists_opp h0 i l; o.localProduct_eq_zero_of_coboundary (isLoc h) fun _ _ => rfl⟩

theorem core (ok : Ok n b S) (h0 : I0 n b S ≤ z.ker) (hs : z.pt.Spans) {r : Type} [Fintype r] (i l : r → Fin (n + 1)) (side : Bool)
    (hside : ∀ s, Out side (i s) (l s)) (L : r → Lin F n) (β : r → (F.G → z.k) × (F.Prime → z.k))
    (hβ : ∀ s, β s ∈ z.arrowsWith (i s) (l s) ((L s).u z.pt))
    (βi : ∀ (s : r) (a : r → z.k), (fun g => ∑ s' with i s' = i s ∧ l s' = l s, a s' * (β s').1 g) ∈ z.own (i s) (l s) → a s = 0)
    (hγ : ∀ s, ∃ γ, IsMate (L s) (i s) (l s) z γ) :
    ∀ᶠ T in big F, ∀ (h : S ≤ T) (y : Point (Y n b T)), y.ker ≤ (z.at h).ker → I0 n b T ≤ y.ker → (∀ s, Steady (L s) (z.at h)) →
      (∀ s, rk (L s) (i s) (l s) y = rk (L s) (i s) (l s) z) → ∀ X ⊆ (y.ker : Set (Y n b T)),
      (∀ d ∈ (upt n b T).fib (z.at h).f S.primes, ∀ x ∈ X, d.1 x = 0) → y.dim + Fintype.card r ≤ (z.at h).tangentDim (X ∪ ts n b T) := by
  choose γ hγ using hγ
  choose ρ o using fun s => exists_opp h0 (i s) (l s)
  have key (s) {v} (hv : v ∈ S.primes) {β} (a : IsLoc v (Y n b S) (z.pt.ratio (i s) (l s)) β)
      (sl : Deep v → β (tau v) = z.pt.slope b (i s) (l s) v * β (frob v))
      (w : Wild v ∧ up v = decide (l s < i s) → ∃ c, ∀ g ∈ Dec v, β g = (L s).u z.pt v g * c) : pr v (Y n b S) β (γ s).1 = 0 :=
    (em _).elim (fun x => let ⟨c, H⟩ := w x; (localProduct_congr H).trans ((hγ s).orth v c))
      fun x => localProduct_eq_zero_of_slope ok.deep h0 (fun e => by simpa [e, Out] using hside s) (hγ s).mem hv x a sl
  filter_upwards [eventually_deep, eventually_move ok h0 hs i l side hside ρ (fun s => (o s).eq) (fun s g _ => (β s).1 g)
    (fun s g _ => (γ s).1 g) (fun s => isCoc (o s).eq (hβ s).1 (hβ s).2.1 (hβ s).2.2.1)
    (fun s => isCoc (o s).eq' (hγ s).1.1 (hγ s).1.2.1 (hγ s).1.2.2.1) βi (fun s => (hγ s).new)
    fun s v hv => key s hv (isLoc (hβ s)) ((hβ s).2.2.2.1 v) fun w => ⟨_, (hβ s).2.2.2.2.1 v w⟩] with T dp H h y le y0 st e X hX fib
  obtain ⟨d, H⟩ := H h
  refine (Nat.add_le_add (Point.dim_le_tangentDim (y0 p_mem_I0) le) (finrank_fintype_fun_eq_card z.k).ge).trans
    (add_le (k := z.k) (A := Der (z.f.comp (lower n b h)) y.ker) (B := Der (z.f.comp (lower n b h)) (X ∪ ts n b T))
    (finite_Der (le (y0 p_mem_I0)) _) (fun d a => ⟨a.1, a.2.1, fun x m => a.2.2 x (m.elim (hX ·) fun ⟨j, e⟩ => e ▸ y0 (t_mem j))⟩)
    (.fst _ _ _ ∘ₗ d) (fun a => ⟨(H a).1.1.1, (H a).1.1.2.1, fun x m => m.elim (fib _ (H a).1 x) ((H a).1.1.2.2 x)⟩)
    fun a ha => funext fun s => ?_)
  obtain ⟨β', c, D⟩ : ∃ β' : F.G → z.k, IsCont (Y n b T) (X := (z.at h).k) β' ∧ IsDer b S.primes (i s) (l s) z.pt (L s)
      {w | w ∈ S.primes ∨ w ∈ T.primes ∧ z.pt.Good w S}
      (fun g => (d a).1 ((upt n b T).ratio (i s) (l s) g) / z.pt.ratio (i s) (l s) g) (β s).1 β' := by
    refine exists_der dp y0 le (z.pt_at h) (st s) ((e s).trans (rk_at h0 h dp ..).symm) (H a).1 ha _ (fun w q => ?_) ?_
      (by rw [arrowsWith_at h0 h dp]; exact hβ s)
    · refine ⟨fun x => q (.inl (x.mem S)), z.isPt.η_zero w fun x => q (.inl (S.mem_primes.2 x.2)), fun j => ?_⟩
      by_cases t : w ∈ T.primes
      · exact (H a).2.1 w (fun x => q (.inr ⟨t, x⟩)) j
      · rw [(isLocPt_universalPoint n b T).η_zero w fun x => t (T.mem_primes.2 x.2)]; exact d_zero (H a).1.1
    · rintro g ⟨w, q, hg⟩
      refine (ratio_map _ z.f ..).trans ((congrArg z.f (ratio_unr ⟨w, fun m => q (.inl (S.mem_primes.2 ?_)), hg⟩)).trans z.f.map_one)
      exact F.mover_smul w ▸ S.isLevel.1.stable _ (F.mover_mem w) _ m
  rw [← (H a).2.2 s (fun g _ => β' g) ⟨fun g g' => by ext ⟨⟩; simp [Matrix.mulVec, dotProduct, (o s).eq, D.mul],
    .pi fun _ => cont_down h c, fun g hg => ⟨funext fun _ => (D.unr g hg).1, (D.unr g hg).2⟩⟩]
  exact Finset.sum_eq_zero fun v hv => key s hv ⟨cont_down h c, fun g hg g' => by simp only [D.mul, D.old v hv g hg, zero_mul, add_zero]⟩
    (D.deep v hv) (D.wild v)

end ArtinAllFields.Gal.GaloisCoincidences
