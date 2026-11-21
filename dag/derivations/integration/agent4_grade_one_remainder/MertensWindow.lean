/- Independent finite replay. The recurrence for n > 1 is
   μ(n) = -∑_{d | n, d < n} μ(d), with μ(1) = 1. -/
private def checkRange (limit : Nat) : Bool := Id.run do
  let mut mu : Array Int := Array.replicate (limit+1) 0
  mu := mu.set! 1 1
  let mut m : Int := 0
  let mut atOne := false
  let mut atFive := false
  for n in [1:limit+1] do
    let v := mu[n]!
    m := m + v
    let sq := m * m
    if sq > n || (sq == n && n != 1) then return false
    if n == 1 then atOne := sq == 1
    if n >= 2 then
      if 5*sq > 4*(n : Int) || (5*sq == 4*(n : Int) && n != 5) then return false
      if n == 5 then atFive := 5*sq == 4*(n : Int)
    if v != 0 then
      let mut k := n+n
      while k ≤ limit do
        mu := mu.modify k (· - v)
        k := k+n
  return atOne && atFive

def main : IO Unit := do
  unless checkRange 1000000 do
    throw (IO.userError "finite Mertens range failed")
  IO.println "Mertens maxima: 1 at 1 and 4/5 at 5."
