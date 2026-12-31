import Gln.ArtinConjecture.AllFields.GaloisPoints.TangentVectorsFromPrimes
import Gln.ArtinConjecture.AllFields.GaloisPoints.LocalRelationsReciprocity
import Gln.ArtinConjecture.AllFields.GaloisPoints.Derivations.KernelSquare
import Gln.ArtinConjecture.AllFields.GaloisPoints.Derivations.LogCharacterDerivatives
import Gln.ArtinConjecture.AllFields.GaloisPoints.Derivations.ConstantTerm
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S T : F.Lev} {z : Point (Y n b S)} {J : Finset F.Prime} {v : F.Prime}

def Point.own (z : Point (Y n b S)) (i l : Fin (n + 1)) : Submodule z.k (F.G → z.k) :=
  .span z.k {h | (h = fun g => z.pt.ratio i l g - 1) ∨ (i.1 + 1 = l.1 ∨ l.1 + 1 = i.1) ∧ h = z.pt.entry i l}

theorem GaloisPointDerivations.dlog_ratio (h0 : I0 n b S ≤ z.ker) (le : S ≤ T) {d} (hd : d ∈ (upt n b T).fib (z.f.comp (lower n b le)) S.primes) (i l)
    (ξ : F.G → z.k) (hξ : ∀ g, ξ g = d.1 ((upt n b T).ratio i l g) / z.pt.ratio i l g) :
    (∀ g h, ξ (g * h) = ξ g + ξ h) ∧ IsCont (Y n b S) ξ ∧ (∀ v ∈ S.primes, ∀ g ∈ Dec v, ξ g = 0) ∧
      ∀ g, ξ g = d.1 ((upt n b T).χ i g) / z.pt.χ i g - d.1 ((upt n b T).χ l g) / z.pt.χ l g := by
  have hP := z.isPt.toIsFlagged
  have hT := (isLocPt_universalPoint n b T).toIsFlagged
  have ht := (I0_le_iff.1 h0).2
  have e : (upt n b T).map (z.f.comp (lower n b le)) = z.pt := z.pt_at le
  choose m v using der_χ hT ((congrArg GPt.t e).trans ht) hd
  obtain ⟨x, hx⟩ : ∃ x : Fin (n + 1) → F.G → z.k, ∀ i g, d.1 ((upt n b T).χ i g) / z.pt.χ i g = x i g := ⟨_, fun _ _ => rfl⟩
  have ne := χ_ne hP ht
  have add (i g h) : x i (g * h) = x i g + x i h := by
    have := ne i g; have := ne i h
    simp only [← hx, m, e, χ_mul hP ht]; field
  have inv (i g) : x i g⁻¹ = -x i g := (MonoidHom.mk' (fun g => Multiplicative.ofAdd (x i g)) (add i)).map_inv g
  have cont (i) : IsCont (Y n b S) (x i) := by
    have : IsCont (Y n b S) fun g => d.1 ((upt n b T).χ i g) := by
      let _ := (lower n b le).toAlgebra
      let _ := (z.f.comp (lower n b le)).toAlgebra
      have : IsScalarTower (Y n b T) (Y n b S) z.k := .of_algebraMap_eq' rfl
      exact (isCont_der (p := p) (A := Y n b T) (R := z.k) ⟨1, by simpa using (I0_le_iff.1 h0).1⟩ hd.1 (hT.cont_y i i)).extend
        (IsCont.jacobson_le (lower n b le))
    exact (this.mul ((hP.cont_y i i).comp continuous_inv)).congr fun g => by rw [← hx, div_eq_mul_inv, ← χ_inv hP ht]; rfl
  have eq (g) : ξ g = x i g - x l g := by
    have := ne i g; have := ne l g
    simp only [hξ, GPt.ratio, hd.1.2.1, ← GPt.χ_map, e, (div_eq_iff (ne _ _)).1 (hx _ _), inv, χ_inv hP ht]; field
  exact ⟨fun g h => by simp only [eq, add]; ring, ((cont i).sub (cont l)).congr fun g => (eq g).symm,
    fun w hw g hg => by simp [eq, ← hx, v _ w hw g hg], by simp only [eq, hx, implies_true]⟩

theorem eventually_move (ok : Ok n b S) (h0 : I0 n b S ≤ z.ker) (hs : z.pt.Spans) {r : Type} [Fintype r]
    (i l : r → Fin (n + 1)) (side : Bool) (hside : ∀ s, Out side (i s) (l s))
    (ρ : r → MatRep F.G Unit z.k) (hρ : ∀ s g, ρ s g () () = z.pt.ratio (i s) (l s) g) (β γ : r → F.G → Unit → z.k)
    (hβ : ∀ s, β s ∈ (ρ s).cocycles (Y n b S) S.set) (hγ : ∀ s, γ s ∈ (ρ s).dual.cocycles (Y n b S) S.set)
    (βi : ∀ (s : r) (a : r → z.k), (fun g => ∑ s' with i s' = i s ∧ l s' = l s, a s' * β s' g ()) ∈ z.own (i s) (l s) → a s = 0)
    (γi : ∀ s, (fun g => γ s g ()) ∉ z.own (l s) (i s)) (h : ∀ s, ∀ v ∈ S.primes, pairAt (Y n b S) (β s) (γ s) v = 0) :
    ∀ᶠ T in big F, ∀ le : S ≤ T, ∃ d : (r → z.k) →ₗ[z.k] (Y n b T → z.k) × (F.Prime → Mat n z.k), ∀ a,
      d a ∈ (upt n b T).fib (z.f.comp (lower n b le)) S.primes ∧
      (∀ w, ¬ z.pt.Good w S → ∀ j, (d a).1 ((upt n b T).η w j) = 0) ∧
      ∀ s β', IsLift (Y n b S) (ρ s) (β s) (fun g => (d a).1 ((upt n b T).ratio (i s) (l s) g) / z.pt.ratio (i s) (l s) g)
        {w | w ∈ S.primes ∨ w ∈ T.primes ∧ z.pt.Good w S} β' → ∑ v ∈ S.primes, pairAt (Y n b S) β' (γ s) v = a s := by
  have hP := z.isPt.toIsFlagged
  obtain ⟨hp, ht⟩ := I0_le_iff.1 h0
  have : CharP z.k p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by simpa using hp)
  have rep (s) : (ρ s).IsRep (Y n b S) S.set := ⟨ResFin.p_mem p _,
    fun _ _ => ((hP.cont_y _ _).mul ((hP.cont_y _ _).comp continuous_inv)).congr fun g => (hρ s g).symm,
    fun g hg => by ext ⟨⟩ ⟨⟩; simp [hρ, GPt.ratio, GaloisPointDerivations.χ_inv hP ht, GaloisPointDerivations.χ_unr hP hg]⟩
  choose e he using fun s => exists_corner (rep s) (hβ s) (hγ s) ok.base.f1 ok.l1 (h s)
  choose u hu using fun s => sum_pair_lift (rep s) (hβ s) (hγ s) (he s)
  have cβ (s) : GaloisPointDerivations.Coc z.pt (i s) (l s) (β s · ()) := fun g h => by simp [(hβ s).mul, Matrix.mulVec, hρ]
  have cγ (s) : GaloisPointDerivations.Coc z.pt (l s) (i s) (γ s · ()) := fun g h => by simp [(hγ s).mul, Matrix.mulVec, hρ, GPt.ratio, mul_comm]
  have ce (s g h) : e s (g * h) = e s g + e s h + γ s g⁻¹ () * β s h () := by simp [(he s).mul]
  filter_upwards [eventually_flow ok h0 hs (fun s => GaloisPointDerivations.th z.pt (i s) (l s) (β s · ()) (γ s · ()) (e s))
    (fun s => (((hP.cont_y _ _).sub (hP.cont_y _ _)).mul (he s).cont).add
      (((hP.cont_y _ _).mul ((hγ s).cont.apply ())).mul ((hβ s).cont.apply ())))
    (fun s g h => by obtain ⟨_, _, q⟩ := GaloisPointDerivations.th_mul hP ht (cβ s) (cγ s) (ce s); simp only [q]; ring)
    (fun s g h hh => by simp [GaloisPointDerivations.th, cβ s g h, cγ s g h, ce, GaloisPointDerivations.χ_mul hP ht, GaloisPointDerivations.χ_unr hP hh, (hβ s).unr h hh, (hγ s).unr h hh, (he s).unr h hh])
    (GaloisPointDerivations.th_indep hP ht hs hside cβ cγ ce βi γi)] with T H le
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset F.Prime, ∀ w, w ∈ Q ↔ w ∈ T.primes ∧ z.pt.Good w S := by
    classical exact ⟨T.primes.filter (z.pt.Good · S), fun _ => Finset.mem_filter⟩
  have good {w} (h : w ∈ Q) := ((hQ w).1 h).2
  have sub : Q ⊆ T.primes \ S.primes := fun w h => Finset.mem_sdiff.2 ⟨((hQ w).1 h).1, (good h).1.notMem⟩
  have ne (s) {w} (h : w ∈ Q) : z.pt.χ (i s) (frob w) ≠ z.pt.χ (l s) (frob w) :=
    (good h).2.ne fun e => by simpa [e, Out] using hside s
  obtain ⟨d, hd⟩ := GaloisPointDerivations.exists_linear (k := z.k) (fun (a : r → z.k) d => d ∈ (upt n b T).fib (z.f.comp (lower n b le)) S.primes ∧
      (∀ w, ¬ z.pt.Good w S → ∀ j, d.1 ((upt n b T).η w j) = 0) ∧ ∀ s, u s • ∑ w ∈ Q,
        (d.1 ((upt n b T).χ (i s) (tau w)) - d.1 ((upt n b T).χ (l s) (tau w))) * theta (ρ s) (β s) (γ s) (e s) (frob w) = a s)
    (fun a => by
      obtain ⟨d, hd, c, h1, h2, h3⟩ := H le fun s => (u s)⁻¹ • a s
      refine ⟨d, hd, fun w h => (h2 w h).2, fun s => eq_inv_smul_iff.1 (.trans ?_ (h3 s))⟩
      refine Finset.sum_subset_zero_on_sdiff sub (fun w h => ?_) fun w h => ?_
      · simp only [Finset.mem_sdiff, hQ] at h
        rw [(h2 w fun g => h.2 ⟨h.1.1, g⟩).1, zero_mul]
      have q (j) : d.1 ((upt n b T).χ j (tau w)) = c w * z.pt.χ j (frob w) := congrFun₂ (h1 w (sub h)) j j
      have := sub_ne_zero.2 (ne s h)
      have := GaloisPointDerivations.χ_ne hP ht (l s) (frob w)
      simp [q, theta, GaloisPointDerivations.th, Matrix.mulVec, hρ, GPt.ratio, GaloisPointDerivations.χ_inv hP ht, (cγ s).inv hP ht]
      field)
    fun t a x a' y ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ => ⟨add_mem (Submodule.smul_mem _ t a1) b1, fun w h j => by simp [a2 w h, b2 w h], fun s => by
      simp only [Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.smul_fst, smul_eq_mul, ← a3, ← b3, Units.smul_def, zsmul_eq_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring⟩
  refine ⟨d, fun a => ⟨(hd a).1, (hd a).2.1, fun s β' hβ' => ?_⟩⟩
  obtain ⟨h1, h2, h3, h4⟩ := GaloisPointDerivations.dlog_ratio h0 le (hd a).1 (i s) (l s) _ fun _ => rfl
  rw [show {w | w ∈ S.primes ∨ w ∈ T.primes ∧ z.pt.Good w S} = (S.primes ∪ Q : Finset F.Prime) by ext; simp [hQ]] at hβ'
  rw [hu s Q _ β' (fun w h => ⟨(good h).1, ?_⟩) h1 h2 h3 hβ', ← (hd a).2.2]
  · refine congrArg _ (Finset.sum_congr rfl fun w h => ?_)
    simp only [h4, GaloisPointDerivations.χ_unr hP (g := tau w) ⟨w.place, mt S.mem_primes.2 (good h).1.notMem, (good h).1.deep.marked.isTau.1.1⟩, div_one]
  · simpa [hρ, GPt.ratio, GaloisPointDerivations.χ_inv hP ht, sub_eq_zero, mul_inv_eq_one₀ (GaloisPointDerivations.χ_ne hP ht _ _)] using ne s h

end ArtinAllFields.Gal
