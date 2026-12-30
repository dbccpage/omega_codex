import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.DenseGenerators

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
section
variable {Q : Type} [Group Q] {g n : ℕ}
theorem prod_ofFn_mul_inv_of_eq_off_index (f f' : Fin n → Q) (i : Fin n) (h : ∀ k, k ≠ i → f' k = f k) :
    (List.ofFn f').prod * (List.ofFn f).prod⁻¹ = ((List.ofFn f).take i).prod * (f' i * (f i)⁻¹) * ((List.ofFn f).take i).prod⁻¹ := by
  have e (f' : Fin n → Q) (h : ∀ k, k ≠ i → f' k = f k) :
      (List.ofFn f').prod = ((List.ofFn f).take i).prod * f' i * ((List.ofFn f).drop (i + 1)).prod := by
    have : List.ofFn f' = (List.ofFn f).set i (f' i) := by
      apply List.ext_getElem (by simp)
      intro k h1 h2
      rw [List.getElem_set]
      split_ifs with hk
      · subst hk; simp
      · simp only [List.getElem_ofFn]; exact h _ fun e => hk (by rw [← e])
    rw [this, List.prod_set, if_pos (by simp)]
  rw [e f' h]
  conv_lhs => rw [e f fun _ _ => rfl]
  group
variable (x y : Fin g → Q) (z : Fin n → Q)
def correctedRelator (a b : Fin g → Q) (c : Fin n → Q) : Q := rel (fun i => a i * x i) (fun i => b i * y i) (fun i => c i * z i * (c i)⁻¹)
theorem relator_mul_inv_of_change_one_handle (x' y' : Fin g → Q) (i : Fin g) (h : ∀ k, k ≠ i → x' k = x k ∧ y' k = y k) :
    rel x' y' z * (rel x y z)⁻¹ = wa x y i * (x' i * y' i * (x' i)⁻¹ * (y' i)⁻¹ * (x i * y i * (x i)⁻¹ * (y i)⁻¹)⁻¹) * (wa x y i)⁻¹ := by
  rw [wa, ← prod_ofFn_mul_inv_of_eq_off_index (fun i => x i * y i * (x i)⁻¹ * (y i)⁻¹) (fun i => x' i * y' i * (x' i)⁻¹ * (y' i)⁻¹) i
    fun k hk => by rw [(h k hk).1, (h k hk).2], rel, rel]
  group
theorem correctedRelator_mulSingle_fst (i : Fin g) (v : Q) : correctedRelator x y z (Pi.mulSingle i ((wa x y i)⁻¹ * v * (wa x y i)⁻¹⁻¹)) 1 1 * (rel x y z)⁻¹ =
    v * (dA x y i)⁻¹ * v⁻¹ * dA x y i := by
  simp only [correctedRelator, Pi.one_apply, one_mul, inv_one, mul_one]
  rw [relator_mul_inv_of_change_one_handle x y z _ _ i fun k hk => by simp [hk], dA]
  simp only [Pi.mulSingle_eq_same]
  group
theorem correctedRelator_mulSingle_snd (i : Fin g) (v : Q) : correctedRelator x y z 1 (Pi.mulSingle i ((wa x y i * x i)⁻¹ * v * (wa x y i * x i)⁻¹⁻¹)) 1 * (rel x y z)⁻¹ =
    v * dB x y i * v⁻¹ * (dB x y i)⁻¹ := by
  simp only [correctedRelator, Pi.one_apply, one_mul, inv_one, mul_one]
  rw [relator_mul_inv_of_change_one_handle x y z _ _ i fun k hk => by simp [hk], dB]
  simp only [Pi.mulSingle_eq_same]
  group
theorem correctedRelator_mulSingle_cusp_conj (i : Fin n) (v : Q) : correctedRelator x y z 1 1 (Pi.mulSingle i v) * (rel x y z)⁻¹ =
    wc x y z i * (v * z i * v⁻¹ * (z i)⁻¹) * (wc x y z i)⁻¹ := by
  simp only [correctedRelator, Pi.one_apply, one_mul]
  have := prod_ofFn_mul_inv_of_eq_off_index z (fun k => (Pi.mulSingle i v : Fin n → Q) k * z k * ((Pi.mulSingle i v : Fin n → Q) k)⁻¹) i fun k hk => by simp [hk]
  simp only [Pi.mulSingle_eq_same] at this
  rw [wc, wa, List.take_of_length_le (by simp), rel, rel, mul_inv_rev, mul_assoc, ← mul_assoc (List.prod _) (List.prod _)⁻¹, this]
  group
theorem correctedRelator_mulSingle_cusp (i : Fin n) (v : Q) : correctedRelator x y z 1 1 (Pi.mulSingle i ((wc x y z i)⁻¹ * v * (wc x y z i)⁻¹⁻¹)) * (rel x y z)⁻¹ =
    v * (dC x y z i)⁻¹ * v⁻¹ * dC x y z i := by
  rw [correctedRelator_mulSingle_cusp_conj, dC]; group
theorem correctedRelator_mul (V : Subgroup Q) [hV : V.Normal] (cm : ∀ u ∈ V, ∀ v ∈ V, u * v = v * u) (a b a' b' : Fin g → Q) (c c' : Fin n → Q)
    (ha : ∀ i, a i ∈ V) (hb : ∀ i, b i ∈ V) (hc : ∀ i, c i ∈ V) (ha' : ∀ i, a' i ∈ V) (hb' : ∀ i, b' i ∈ V) (hc' : ∀ i, c' i ∈ V) :
    correctedRelator x y z (a * a') (b * b') (c * c') = correctedRelator x y z a b c * (rel x y z)⁻¹ * correctedRelator x y z a' b' c' := by
  have m {u u' w w' : Q} (h : u * w⁻¹ ∈ V) (h' : u' * w'⁻¹ ∈ V) : u * u' * (w * w')⁻¹ ∈ V := by
    have := V.mul_mem h (hV.conj_mem _ h' w)
    convert this using 1; group
  have iv {u w : Q} (h : u * w⁻¹ ∈ V) : u⁻¹ * w⁻¹⁻¹ ∈ V := by
    have := hV.conj_mem _ (V.inv_mem h) u⁻¹
    convert this using 1; group
  let D : Subgroup (Q × Q × Q) :=
    { carrier := {t | t.1 * t.2.2⁻¹ ∈ V ∧ t.2.1 * t.2.2⁻¹ ∈ V}
      mul_mem' := fun h h' => ⟨m h.1 h'.1, m h.2 h'.2⟩
      one_mem' := by simp
      inv_mem' := fun h => ⟨iv h.1, iv h.2⟩ }
  let T : D →* Q := MonoidHom.mk' (fun t => t.1.1 * t.1.2.2⁻¹ * t.1.2.1) (by
    rintro ⟨⟨u, v, w⟩, h1, h2⟩ ⟨⟨u', v', w'⟩, h1', h2'⟩
    have := cm _ h2 _ (hV.conj_mem _ h1' w)
    change u * u' * (w * w')⁻¹ * (v * v') = u * w⁻¹ * v * (u' * w'⁻¹ * v')
    dsimp only at this
    calc _ = u * w⁻¹ * (w * (u' * w'⁻¹) * w⁻¹ * (v * w⁻¹)) * w * v' := by group
      _ = _ := by rw [← this]; group)
  have k {γ : Q} (h : γ ∈ V) (w : Q) : γ * w * γ⁻¹ * w⁻¹ ∈ V := by
    have := V.mul_mem h (hV.conj_mem _ (V.inv_mem h) w)
    convert this using 1; group
  let X : Fin g → D := fun i => ⟨(a i * x i, a' i * x i, x i), by simpa using ha i, by simpa using ha' i⟩
  let Y : Fin g → D := fun i => ⟨(b i * y i, b' i * y i, y i), by simpa using hb i, by simpa using hb' i⟩
  let Z : Fin n → D := fun i => ⟨(c i * z i * (c i)⁻¹, c' i * z i * (c' i)⁻¹, z i), k (hc i) _, k (hc' i) _⟩
  have h1 : (rel X Y Z).1.1 = correctedRelator x y z a b c := map_rel X Y Z ((MonoidHom.fst _ _).comp D.subtype)
  have h2 : (rel X Y Z).1.2.1 = correctedRelator x y z a' b' c' := map_rel X Y Z (((MonoidHom.fst _ _).comp (MonoidHom.snd _ _)).comp D.subtype)
  have h3 : (rel X Y Z).1.2.2 = rel x y z := map_rel X Y Z (((MonoidHom.snd _ _).comp (MonoidHom.snd _ _)).comp D.subtype)
  rw [← h1, ← h2, ← h3]
  refine Eq.trans ?_ (map_rel X Y Z T).symm
  rw [correctedRelator]
  congr 1 <;> funext i
  · change a i * a' i * x i = a i * x i * (x i)⁻¹ * (a' i * x i); group
  · change b i * b' i * y i = b i * y i * (y i)⁻¹ * (b' i * y i); group
  · change c i * c' i * z i * (c i * c' i)⁻¹ = c i * z i * (c i)⁻¹ * (z i)⁻¹ * (c' i * z i * (c' i)⁻¹)
    have e1 := cm _ (hc' i) _ (hV.conj_mem _ (V.inv_mem (hc i)) (z i))
    have e2 := cm _ (hc i) _ (hc' i)
    calc _ = c i * c' i * z i * (c' i * c i)⁻¹ := by rw [e2]
      _ = c i * (c' i * (z i * (c i)⁻¹ * (z i)⁻¹)) * z i * (c' i)⁻¹ := by group
      _ = _ := by rw [e1]; group
theorem correctedRelator_mul_relator_inv_mem (V : Subgroup Q) [hV : V.Normal] (a b : Fin g → Q) (c : Fin n → Q)
    (ha : ∀ i, a i ∈ V) (hb : ∀ i, b i ∈ V) (hc : ∀ i, c i ∈ V) : correctedRelator x y z a b c * (rel x y z)⁻¹ ∈ V := by
  rw [← QuotientGroup.ker_mk' V] at ha hb hc ⊢
  simp only [MonoidHom.mem_ker] at ha hb hc ⊢
  simp only [map_mul, map_inv, correctedRelator, map_rel, ha, hb, hc, one_mul, inv_one, mul_one, mul_inv_cancel]
theorem map_correctedRelator {Q' : Type} [Group Q'] (t : Q →* Q') (a b : Fin g → Q) (c : Fin n → Q) :
    t (correctedRelator x y z a b c) = correctedRelator (fun i => t (x i)) (fun i => t (y i)) (fun i => t (z i)) (fun i => t (a i)) (fun i => t (b i)) (fun i => t (c i)) := by
  simp only [correctedRelator, map_rel, map_mul, map_inv]
theorem correctedRelator_one : correctedRelator x y z 1 1 1 = rel x y z := by simp [correctedRelator]
theorem continuous_correctedRelator [TopologicalSpace Q] [IsTopologicalGroup Q] :
    Continuous fun s : (Fin g → Q) × (Fin g → Q) × (Fin n → Q) => correctedRelator x y z s.1 s.2.1 s.2.2 := by
  simp only [correctedRelator, rel, List.ofFn_eq_map]
  refine (continuous_list_prod _ fun i _ => ?_).mul (continuous_list_prod _ fun i _ => ?_) <;> fun_prop
end
end ProPGrothendieck.CuspidalExtension
